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
public import PaperLib.GroupTheory.Centralizer.PrimeQuotient

import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Section 3 (Part 1): CA-Groups and Subgroup Isoclinism Criteria

Formalization of the CA-group characterization, subgroup isoclinism criteria, dihedral and
Frobenius central-quotient propositions, maximal non-abelian subgroup lemma, and prime-product /
prime-cube central-quotient subgroup isoclinism theorems from Section 3 of S. J. Baishya,
*On groups with same number of centralizers* (`arXiv:2305.17621`),
`main.tex` (lines 246–340 and 467–485).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.IsCAGroup`, `Group.IsIsoclinic`,
`Group.HasCentralizerCount`, `Group.centSet`, `TauCeti.IsFrobeniusComplement`, `DihedralGroup`).

## Main declarations

* `prop_isCAGroup_iff_forall_nonabelian_center_eq`, `prop_isCAGroup_quotient_center_mulEquiv`:
  CA-group characterization via $Z(H) = Z(G) \cap H$ for non-abelian $H \le G$ and the induced
  isomorphism $H / Z(H) \cong H Z(G) / Z(G) \le G / Z(G)$.
* `cor_ca_group_center_commutator_eq_bot`: if $Z(G') = \{1\}$ in a CA-group $G$, then $G$ is
  isoclinic to $G / Z(G)$, which is again a CA-group with the same centralizer count.
* `prop_dihedral_quotient_subgroup_isoclinism`: groups with $G / Z(G) \cong D_{2n}$ ($n \ge 1$) are
  $(n + 2)$-centralizer CA-groups; any non-abelian $H \le G$ satisfies $H / Z(H) \cong D_{2n/d}$
  for some $d \mid n$, and $|\mathrm{Cent}(G)| = |\mathrm{Cent}(H)|$ implies isoclinism.
* `prop_sup_center_eq_top_iff_isIsoclinic`,
  `prop_centSet_eq_iff_isIsoclinic_of_quotient_center_mulEquiv`,
  `prop_quotient_center_mulEquiv_iff_isIsoclinic_of_isCAGroup`: subgroup isoclinism criteria for
  $n$-centralizer groups and $n$-centralizer CA-groups.
* `thm_prime_mul_prime_quotient_subgroup_isIsoclinic`: if $|G / Z(G)| = p q$ ($p \le q$ primes)
  and $H \le G$ is non-abelian, then $G$ is isoclinic with $H$ and both are $(q + 2)$-centralizer.
* `prop_frobenius_quotient_center_centralizer_count`: finite groups whose central quotient is a
  Frobenius group $(K / Z(G)) \rtimes (H / Z(G))$ with $K, H$ abelian satisfy
  $|\mathrm{Cent}(G)| = |G'| + 2$.
* `lem_maximal_nonabelian_subgroup_ca_group`, `lem_maximal_proper_nonabelian_subgroup_ca_group`:
  a maximal non-abelian subgroup `M` of a CA-group `G` satisfies either `Z(M) = Z(G)` or
  `Group.IsIsoclinic G M`.
* `prop_prime_cube_quotient_subgroup_isIsoclinic`,
  `prop_prime_cube_quotient_subgroup_isIsoclinic_ncard`: a non-abelian subgroup `H` of a group `G`
  with `Nat.card (G ⧸ Subgroup.center G) = p ^ 3` (`p` prime) and equal centralizer count is
  isoclinic to `G`.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* Proposition 3.1 (`main.tex:246-248`): `prop_isCAGroup_iff_forall_nonabelian_center_eq`,
  `prop_isCAGroup_quotient_center_mulEquiv`.
* Corollary 3.2 (`main.tex:256-258`): `cor_ca_group_center_commutator_eq_bot`.
* Proposition 3.3 (`main.tex:270-277`): `prop_dihedral_quotient_subgroup_isoclinism`.
* Proposition 3.4 (`main.tex:293-295`): `prop_sup_center_eq_top_iff_isIsoclinic`.
* Proposition 3.5 (`main.tex:303-305`):
  `prop_centSet_eq_iff_isIsoclinic_of_quotient_center_mulEquiv`.
* Proposition 3.6 (`main.tex:316-318`):
  `prop_quotient_center_mulEquiv_iff_isIsoclinic_of_isCAGroup`.
* Theorem 3.7 (`main.tex:326-328`): `thm_prime_mul_prime_quotient_subgroup_isIsoclinic`.
* Proposition 3.8 (`main.tex:337-339`): `prop_frobenius_quotient_center_centralizer_count`.
* Lemma 3.16 (`main.tex:467-469`): `lem_maximal_nonabelian_subgroup_ca_group`,
  `lem_maximal_proper_nonabelian_subgroup_ca_group`.
* Proposition 3.17 (`main.tex:477-479`): `prop_prime_cube_quotient_subgroup_isIsoclinic`,
  `prop_prime_cube_quotient_subgroup_isIsoclinic_ncard`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped IsMulCommutative

/-! ### 1. Private Helpers for Subgroup Centers and Central Quotients -/

section PrivateHelpers

private lemma center_subgroup_eq_of_encard_centSet_eq {G : Type*} [Group G]
    (hfin : (Group.centSet G).Finite) {H : Subgroup G}
    (hcard : (Group.centSet G).encard = (Group.centSet H).encard) :
    Subgroup.center H = (Subgroup.center G).subgroupOf H := by
  have hfinH : (Group.centSet H).Finite := by
    rw [← Set.encard_ne_top_iff, ← hcard, Set.encard_ne_top_iff]; exact hfin
  have hncard : (Group.centSet H).ncard = (Group.centSet G).ncard := by
    rw [← Nat.cast_inj (R := ℕ∞), hfinH.cast_ncard_eq, hfin.cast_ncard_eq, hcard]
  have hleZ : (Subgroup.center G).subgroupOf H ≤ Subgroup.center H := fun ⟨x, _⟩ hx ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hx y)
  refine le_antisymm ?_ hleZ
  by_contra hnot
  have hlt : (Subgroup.center G).subgroupOf H < Subgroup.center H :=
    lt_of_le_of_ne hleZ fun heq ↦ hnot heq.symm.le
  have hle1 := Group.ncard_centSet_add_one_le_centSetIn
    (hfin.subset (Group.centSetIn_subset_centSet H)) hlt
  have hle2 := Set.ncard_le_ncard (Group.centSetIn_subset_centSet H) hfin
  omega

private lemma sup_center_eq_top_of_center_eq_of_finite_quotient {G : Type*} [Group G]
    [Finite (G ⧸ Subgroup.center G)] {H : Subgroup G}
    (hZ : Subgroup.center H = (Subgroup.center G).subgroupOf H)
    (he : Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H)) :
    H ⊔ Subgroup.center G = ⊤ := by
  obtain ⟨eQ⟩ := he
  let π := QuotientGroup.mk' (Subgroup.center G)
  let φ : H →* G ⧸ Subgroup.center G := π.comp H.subtype
  have hker : Subgroup.center H = φ.ker := by
    rw [hZ]; ext x; simp [φ, π, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hrange : φ.range = H.map π := by ext q; simp [φ, Subgroup.mem_map]
  let eH : H ⧸ Subgroup.center H ≃* H.map π :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))
  have hcard : Nat.card ↥(H.map π) = Nat.card (G ⧸ Subgroup.center G) := by
    rw [← Nat.card_congr eH.toEquiv, ← Nat.card_congr eQ.toEquiv]
  have hcomap := congrArg (Subgroup.comap π) (Subgroup.eq_top_of_card_eq (H.map π) hcard)
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap

private lemma finite_centSet_of_finite_quotient_center {K : Type*} [Group K]
    [Finite (K ⧸ Subgroup.center K)] : (Group.centSet K).Finite := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center K)
  let _ := Fintype.ofFinite (K ⧸ Subgroup.center K)
  let s : Finset (Subgroup K) :=
    Finset.univ.image (fun S : Subgroup (K ⧸ Subgroup.center K) ↦ S.comap π)
  refine (Finset.finite_toSet s).subset ?_
  rintro C ⟨x, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(Subgroup.centralizer {x}).map π,
    Finset.mem_univ _, Subgroup.comap_map_eq_self
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)⟩)

end PrivateHelpers

/-! ### 2. CA-Group Characterization and Subgroup Isoclinism Criteria -/

section SubgroupCriteria

/-- An arbitrary group `G` is a CA-group if and only if every non-abelian subgroup `H ≤ G`
satisfies `Subgroup.center H = (Subgroup.center G).subgroupOf H`. -/
theorem prop_isCAGroup_iff_forall_nonabelian_center_eq {G : Type*} [Group G] :
    Group.IsCAGroup G ↔
      ∀ H : Subgroup G, ¬ IsMulCommutative H →
        Subgroup.center H = (Subgroup.center G).subgroupOf H :=
  Group.isCAGroup_iff_forall_nonabelian_center_eq

/-- For any non-abelian subgroup `H` of a CA-group `G`, `H ⧸ Z(H)` is isomorphic to
`(H ⊔ Z(G)).map (QuotientGroup.mk' Z(G)) ≤ G ⧸ Z(G)`. -/
theorem prop_isCAGroup_quotient_center_mulEquiv {G : Type*} [Group G] (hCA : Group.IsCAGroup G)
    {H : Subgroup G} (hH : ¬ IsMulCommutative H) :
    Nonempty (H ⧸ Subgroup.center H ≃*
      (H ⊔ Subgroup.center G).map (QuotientGroup.mk' (Subgroup.center G))) := by
  have hmap : H.map (QuotientGroup.mk' (Subgroup.center G)) =
      (H ⊔ Subgroup.center G).map (QuotientGroup.mk' (Subgroup.center G)) := by
    rw [Subgroup.map_sup]
    have hZ : (Subgroup.center G).map (QuotientGroup.mk' (Subgroup.center G)) = ⊥ := by
      ext q; simp
    rw [hZ, sup_bot_eq]
  exact ⟨(Group.quotientCenterMulEquivOfIsCAGroup hCA hH).trans (MulEquiv.subgroupCongr hmap)⟩

/-- If `Subgroup.center (_root_.commutator G) = ⊥` in a CA-group `G`, then `G` is isoclinic to
`G ⧸ Subgroup.center G`, `G ⧸ Subgroup.center G` is a CA-group, and if `G` is `n`-centralizer
then `G ⧸ Subgroup.center G` is also `n`-centralizer. -/
theorem cor_ca_group_center_commutator_eq_bot {G : Type*} [Group G] (hCA : Group.IsCAGroup G)
    (hZ : Subgroup.center (_root_.commutator G) = ⊥) :
    Group.IsIsoclinic G (G ⧸ Subgroup.center G) ∧
      Group.IsCAGroup (G ⧸ Subgroup.center G) ∧
      ∀ n : ℕ, Group.HasCentralizerCount G n →
        Group.HasCentralizerCount (G ⧸ Subgroup.center G) n := by
  have hiso : Group.IsIsoclinic G (G ⧸ Subgroup.center G) :=
    Group.isIsoclinic_quotient_center_of_center_commutator_eq_bot hZ
  exact ⟨hiso, hiso.isCAGroup_iff.mp hCA, fun _ hG ↦ hiso.hasCentralizerCount_iff.mp hG⟩

/-- For any `n`-centralizer group `G` and subgroup `H ≤ G`, `H ⊔ Subgroup.center G = ⊤` if and
only if `Group.IsIsoclinic G H`. -/
theorem prop_sup_center_eq_top_iff_isIsoclinic {G : Type*} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (H : Subgroup G) :
    H ⊔ Subgroup.center G = ⊤ ↔ Group.IsIsoclinic G H := by
  refine ⟨Group.isIsoclinic_of_sup_center_eq_top, fun hiso ↦ ?_⟩
  have : Finite (G ⧸ Subgroup.center G) :=
    Group.finite_quotient_center_of_finite_centSet hG.finite_centSet
  have hcard := hiso.encard_centSet_eq
  obtain ⟨e⟩ := (Group.isIsoclinic_iff _ _).mp hiso
  exact sup_center_eq_top_of_center_eq_of_finite_quotient
    (center_subgroup_eq_of_encard_centSet_eq hG.finite_centSet hcard) ⟨e.quotCenterEquiv⟩

/-- For any `n`-centralizer group `G` and subgroup `H ≤ G` with `G ⧸ Z(G) ≃* H ⧸ Z(H)`,
`(Group.centSet G).encard = (Group.centSet H).encard` if and only if `Group.IsIsoclinic G H`. -/
theorem prop_centSet_eq_iff_isIsoclinic_of_quotient_center_mulEquiv {G : Type*} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (H : Subgroup G)
    (he : Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H)) :
    (Group.centSet G).encard = (Group.centSet H).encard ↔ Group.IsIsoclinic G H := by
  refine ⟨fun hcard ↦ ?_, fun hiso ↦ hiso.encard_centSet_eq⟩
  have : Finite (G ⧸ Subgroup.center G) :=
    Group.finite_quotient_center_of_finite_centSet hG.finite_centSet
  exact Group.isIsoclinic_of_sup_center_eq_top
    (sup_center_eq_top_of_center_eq_of_finite_quotient
      (center_subgroup_eq_of_encard_centSet_eq hG.finite_centSet hcard) he)

/-- For any `n`-centralizer CA-group `G` and subgroup `H ≤ G`, `G ⧸ Z(G) ≃* H ⧸ Z(H)` if and only
if `Group.IsIsoclinic G H`; in particular, isomorphic central quotients imply equal centralizer
cardinalities. -/
theorem prop_quotient_center_mulEquiv_iff_isIsoclinic_of_isCAGroup {G : Type*} [Group G] {n : ℕ}
    (hG : Group.HasCentralizerCount G n) (hCA : Group.IsCAGroup G) (H : Subgroup G) :
    (Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H) ↔ Group.IsIsoclinic G H) ∧
      (Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H) →
        (Group.centSet G).encard = (Group.centSet H).encard) := by
  have hiff :
      Nonempty (G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H) ↔ Group.IsIsoclinic G H := by
    refine ⟨fun ⟨eQ⟩ ↦ ?_, fun hiso ↦
      let ⟨e⟩ := (Group.isIsoclinic_iff _ _).mp hiso; ⟨e.quotCenterEquiv⟩⟩
    have : Finite (G ⧸ Subgroup.center G) :=
      Group.finite_quotient_center_of_finite_centSet hG.finite_centSet
    by_cases hH : IsMulCommutative H
    · have hZH : Subgroup.center H = ⊤ := @Subgroup.center_eq_top H _ hH
      have : Subsingleton (H ⧸ Subgroup.center H) := QuotientGroup.subsingleton_iff.mpr hZH
      have : Subsingleton (G ⧸ Subgroup.center G) := eQ.toEquiv.subsingleton
      have hZG : Subgroup.center G = ⊤ := QuotientGroup.subsingleton_iff.mp ‹_›
      exact Group.isIsoclinic_of_sup_center_eq_top (by rw [hZG, sup_top_eq])
    · exact Group.isIsoclinic_of_sup_center_eq_top
        (sup_center_eq_top_of_center_eq_of_finite_quotient
          (Group.isCAGroup_iff_forall_nonabelian_center_eq.mp hCA H hH) ⟨eQ⟩)
  exact ⟨hiff, fun he ↦ (hiff.mp he).encard_centSet_eq⟩

/-- If `H` is a non-abelian subgroup of `G` and `G ⧸ Subgroup.center G ≃* DihedralGroup n`
(`1 ≤ n`), then (1) `G` is an `(n + 2)`-centralizer CA-group,
(2) `H ⧸ Subgroup.center H ≃* DihedralGroup (n / d)` for some divisor `d ∣ n`, and
(3) `(Group.centSet G).encard = (Group.centSet H).encard` implies `Group.IsIsoclinic G H`. -/
theorem prop_dihedral_quotient_subgroup_isoclinism {G : Type*} [Group G] (H : Subgroup G)
    (hH : ¬ IsMulCommutative H) {n : ℕ} (hn : 1 ≤ n)
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃* DihedralGroup n)) :
    (Group.HasCentralizerCount G (n + 2) ∧ Group.IsCAGroup G) ∧
      (∃ d : ℕ, d ∣ n ∧ Nonempty (H ⧸ Subgroup.center H ≃* DihedralGroup (n / d))) ∧
      ((Group.centSet G).encard = (Group.centSet H).encard → Group.IsIsoclinic G H) := by
  obtain ⟨eQ⟩ := hQ
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hcycD : IsCyclic (DihedralGroup 1) :=
      isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) (by rw [DihedralGroup.nat_card])
    have hcycQ : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_injective eQ.toMonoidHom eQ.injective
    have : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
    exact hH inferInstance
  have hCA_cnt := Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral hn2 eQ
  let π := QuotientGroup.mk' (Subgroup.center G)
  let K : Subgroup (DihedralGroup n) := (H.map π).map eQ.toMonoidHom
  have eHK : H ⧸ Subgroup.center H ≃* K :=
    (Group.quotientCenterMulEquivOfIsCAGroup hCA_cnt.1 hH).trans
      (Subgroup.equivMapOfInjective (H.map π) eQ.toMonoidHom eQ.injective)
  have hK_not_cyc : ¬ IsCyclic K := fun _ ↦ hH <| by
    have hcycH : IsCyclic (H ⧸ Subgroup.center H) :=
      isCyclic_of_injective eHK.toMonoidHom eHK.injective
    exact isMulCommutative_of_isCyclic_quotient_center_self ↥H
  have hK_not_rot : ¬ K ≤ TauCeti.dihedralRotations n := fun hle ↦ hK_not_cyc <|
    have : IsCyclic (TauCeti.dihedralRotations n) := TauCeti.isCyclic_dihedralRotations n
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  have hspec := DihedralGroup.subgroup_closure_r_sr (by omega : 0 < n) hK_not_rot
  generalize hd₀_def : Nat.card ↥(K ⊓ TauCeti.dihedralRotations n) = d₀ at hspec
  obtain ⟨hd₀_dvd, j, _, hKeq⟩ := hspec
  have hKeq' : K = DihedralGroup.dihedralSubgroup n d₀ j :=
    hKeq.trans (DihedralGroup.dihedralSubgroup_def n d₀ j).symm
  have eHD : H ⧸ Subgroup.center H ≃* DihedralGroup d₀ :=
    eHK.trans ((MulEquiv.subgroupCongr hKeq').trans
      (DihedralGroup.dihedralSubgroupMulEquiv (by omega : 0 < n) hd₀_dvd j))
  have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd (by omega)
  have hd₀_two : 2 ≤ d₀ := by
    by_contra hlt
    have hd₁ : d₀ = 1 := by omega
    subst hd₁
    have hcycD : IsCyclic (DihedralGroup 1) :=
      isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) (by rw [DihedralGroup.nat_card])
    have hcycH : IsCyclic (H ⧸ Subgroup.center H) :=
      isCyclic_of_injective eHD.toMonoidHom eHD.injective
    exact hK_not_cyc (isCyclic_of_surjective _ eHK.surjective)
  refine ⟨⟨hCA_cnt.2, hCA_cnt.1⟩, ⟨n / d₀, Nat.div_dvd_of_dvd hd₀_dvd, ⟨by
    rw [Nat.div_div_self hd₀_dvd (by omega : n ≠ 0)]; exact eHD⟩⟩, fun henc ↦ ?_⟩
  have hH_cnt := (Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral hd₀_two eHD).2
  have hfinG : (Group.centSet G).Finite := hCA_cnt.2.finite_centSet
  have hfinH : (Group.centSet H).Finite := hH_cnt.finite_centSet
  have hncard : (Group.centSet G).ncard = (Group.centSet H).ncard := by
    rw [← Nat.cast_inj (R := ℕ∞), hfinG.cast_ncard_eq, hfinH.cast_ncard_eq]
    exact henc
  have hd₀_eq : d₀ = n := by
    have h1 := hCA_cnt.2.ncard_centSet
    have h2 := hH_cnt.ncard_centSet
    omega
  subst hd₀_eq
  exact (prop_centSet_eq_iff_isIsoclinic_of_quotient_center_mulEquiv
    hCA_cnt.2 H ⟨eQ.trans eHD.symm⟩).mp henc

end SubgroupCriteria

/-! ### 3. Prime-Product, Frobenius, Maximal Subgroup, and Prime-Cube Criteria -/

section PrimeAndMaximalCriteria

/-- If `H` is a non-abelian subgroup of `G` and `Nat.card (G ⧸ Subgroup.center G) = p * q`
(`p ≤ q` primes), then `G` is isoclinic to `H` and both `G` and `H` are `(q + 2)`-centralizer
groups. -/
theorem thm_prime_mul_prime_quotient_subgroup_isIsoclinic {G : Type*} [Group G] (H : Subgroup G)
    (hH : ¬ IsMulCommutative H) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p * q) :
    Group.IsIsoclinic G H ∧
      Group.HasCentralizerCount G (q + 2) ∧ Group.HasCentralizerCount H (q + 2) := by
  obtain ⟨hCA, hcntG, _, _⟩ :=
    Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_mul_prime
      hp hq hpq hcard
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let eHZ := Group.quotientCenterMulEquivOfIsCAGroup hCA hH
  have hdvd : Nat.card ↥(H.map π) ∣ p * q := by
    have h := Subgroup.card_dvd_of_le (le_top : H.map π ≤ ⊤)
    rwa [Subgroup.card_top, hcard] at h
  have hncyc : ¬ IsCyclic ↥(H.map π) := fun _ ↦ hH <| by
    have : IsCyclic (H ⧸ Subgroup.center H) :=
      isCyclic_of_injective eHZ.toMonoidHom eHZ.injective
    exact isMulCommutative_of_isCyclic_quotient_center_self ↥H
  have hcard_eq : Nat.card ↥(H.map π) = p * q := by
    set m := Nat.card ↥(H.map π)
    have hnot1 : m ≠ 1 := fun h1 ↦ hncyc <| by
      have : Subsingleton ↥(H.map π) := Finite.card_le_one_iff_subsingleton.mp h1.le
      infer_instance
    have hnotp : m ≠ p := fun hp_eq ↦ hncyc <| by
      have : Fact p.Prime := ⟨hp⟩; exact isCyclic_of_prime_card hp_eq
    have hnotq : m ≠ q := fun hq_eq ↦ hncyc <| by
      have : Fact q.Prime := ⟨hq⟩; exact isCyclic_of_prime_card hq_eq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · have hdvd' : m ∣ p ^ 2 := by rwa [sq]
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd'
      interval_cases k
      · exact absurd hk_eq hnot1
      · exact absurd (hk_eq.trans (pow_one p)) hnotp
      · exact hk_eq.trans (sq p)
    · have hcop_pq : p.Coprime q :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hm_eq : m = m.gcd p * m.gcd q :=
        (Nat.gcd_eq_left hdvd).symm.trans (hcop_pq.gcd_mul m)
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right m p) with hp1 | hpp <;>
        rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right m q) with hq1 | hqq
      · rw [hp1, hq1, mul_one] at hm_eq; exact absurd hm_eq hnot1
      · rw [hp1, hqq, one_mul] at hm_eq; exact absurd hm_eq hnotq
      · rw [hpp, hq1, mul_one] at hm_eq; exact absurd hm_eq hnotp
      · rw [hpp, hqq] at hm_eq; exact hm_eq
  have htop_map : H.map π = ⊤ := Subgroup.eq_top_of_card_eq (H.map π) (hcard_eq.trans hcard.symm)
  have hsup : H ⊔ Subgroup.center G = ⊤ := by
    have hcomap := congrArg (Subgroup.comap π) htop_map
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
  have hiso : Group.IsIsoclinic G H := Group.isIsoclinic_of_sup_center_eq_top hsup
  exact ⟨hiso, hcntG, hiso.hasCentralizerCount_iff.mp hcntG⟩

/-- If `G` is a finite group whose central quotient splits as a Frobenius group
`(K / Z(G)) ⋊ (H / Z(G))` with `K` and `H` abelian, then `G` is a `(|G'| + 2)`-centralizer
group. -/
theorem prop_frobenius_quotient_center_centralizer_count {G : Type*} [Group G] [Finite G]
    {K H : Subgroup G} [K.Normal] (hZK : Subgroup.center G ≤ K) (hZH : Subgroup.center G ≤ H)
    (hK_comm : IsMulCommutative K) (hH_comm : IsMulCommutative H)
    (hcomp : (K.map (QuotientGroup.mk' (Subgroup.center G))).IsComplement'
      (H.map (QuotientGroup.mk' (Subgroup.center G))))
    (hFrob : TauCeti.IsFrobeniusComplement (H.map (QuotientGroup.mk' (Subgroup.center G)))) :
    Group.HasCentralizerCount G (Nat.card (_root_.commutator G) + 2) :=
  Group.hasCentralizerCount_commutator_add_two_of_frobenius_quotient_center
    hZK hZH hK_comm hH_comm hcomp hFrob

/-- If `M` is a maximal proper subgroup of a CA-group `G` that is non-abelian (equivalently, a
maximal element among proper non-abelian subgroups of `G`), then either
`(Subgroup.center M).map M.subtype = Subgroup.center G` or `Group.IsIsoclinic G M`. -/
theorem lem_maximal_nonabelian_subgroup_ca_group {G : Type*} [Group G]
    (hCA : Group.IsCAGroup G) (M : Subgroup G) (hM : IsCoatom M)
    (hM_non : ¬ IsMulCommutative M) :
    (Subgroup.center M).map M.subtype = Subgroup.center G ∨ Group.IsIsoclinic G M := by
  rcases hM.le_iff.mp (le_sup_left : M ≤ M ⊔ Subgroup.center G) with htop | hM_eq
  · exact Or.inr (Group.isIsoclinic_of_sup_center_eq_top htop)
  · left
    rw [Group.isCAGroup_iff_forall_nonabelian_center_eq.mp hCA M hM_non,
      Subgroup.map_subgroupOf_eq_of_le (sup_le_iff.mp hM_eq.le).2]

/-- Equivalent formulation for a proper subgroup `M` maximal among proper non-abelian subgroups of
a CA-group `G`: since every subgroup strictly containing a non-abelian subgroup is non-abelian, `M`
is a coatom and satisfies either `(Subgroup.center M).map M.subtype = Subgroup.center G` or
`Group.IsIsoclinic G M`. -/
theorem lem_maximal_proper_nonabelian_subgroup_ca_group {G : Type*} [Group G]
    (hCA : Group.IsCAGroup G) (M : Subgroup G) (hM_ne : M ≠ ⊤)
    (hM_non : ¬ IsMulCommutative M)
    (hM_max : ∀ K : Subgroup G, M < K → ¬ IsMulCommutative K → K = ⊤) :
    (Subgroup.center M).map M.subtype = Subgroup.center G ∨ Group.IsIsoclinic G M := by
  have hcoat : IsCoatom M := ⟨hM_ne, fun K hMK ↦ hM_max K hMK fun hKcomm ↦ hM_non ⟨⟨fun a b ↦
    Subtype.ext (congrArg (Subtype.val : K → G)
      (@mul_comm' _ _ hKcomm ⟨a.1, hMK.le a.2⟩ ⟨b.1, hMK.le b.2⟩))⟩⟩⟩
  exact lem_maximal_nonabelian_subgroup_ca_group hCA M hcoat hM_non

/-- If `H` is a non-abelian subgroup of a group `G` with
`Nat.card (G ⧸ Subgroup.center G) = p ^ 3` (`p` prime) and
`(Group.centSet G).encard = (Group.centSet H).encard`, then `G` is isoclinic to `H`. -/
theorem prop_prime_cube_quotient_subgroup_isIsoclinic {G : Type*} [Group G] (H : Subgroup G)
    (hH : ¬ IsMulCommutative H) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 3)
    (henc : (Group.centSet G).encard = (Group.centSet H).encard) :
    Group.IsIsoclinic G H := by
  have hCA : Group.IsCAGroup G := Group.isCAGroup_of_natCard_quotient_center_eq_prime_cube hp hcard
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  let π := QuotientGroup.mk' (Subgroup.center G)
  let eHZ := Group.quotientCenterMulEquivOfIsCAGroup hCA hH
  have hdvd : Nat.card ↥(H.map π) ∣ p ^ 3 := by
    have h := Subgroup.card_dvd_of_le (le_top : H.map π ≤ ⊤)
    rwa [Subgroup.card_top, hcard] at h
  have hncyc : ¬ IsCyclic ↥(H.map π) := fun _ ↦ hH <| by
    have : IsCyclic (H ⧸ Subgroup.center H) :=
      isCyclic_of_injective eHZ.toMonoidHom eHZ.injective
    exact isMulCommutative_of_isCyclic_quotient_center_self ↥H
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk0 : k ≠ 0 := fun h0 ↦ hncyc <| by
    rw [h0, pow_zero] at hk_eq
    have : Subsingleton ↥(H.map π) := Finite.card_le_one_iff_subsingleton.mp hk_eq.le
    infer_instance
  have hk1 : k ≠ 1 := fun h1 ↦ hncyc <| by
    have : Fact p.Prime := ⟨hp⟩; exact isCyclic_of_prime_card (hk_eq.trans (h1 ▸ pow_one p))
  have hk2 : k ≠ 2 := fun h2 ↦ by
    have hHZ_sq : Nat.card (H ⧸ Subgroup.center H) = p ^ 2 :=
      (Nat.card_congr eHZ.toEquiv).trans (h2 ▸ hk_eq)
    have hcntH := (Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq
      hp hHZ_sq).2
    have hencH := Group.hasCentralizerCount_iff_encard.mp hcntH
    have hp2 : 2 ≤ p := hp.two_le
    rcases Group.hasCentralizerCount_of_natCard_quotient_center_eq_prime_cube hp hcard with
      ⟨hcntG, _⟩ | hcntG
    · have hnat_eq : p ^ 2 + 2 = p + 2 := Nat.cast_injective
        ((Group.hasCentralizerCount_iff_encard.mp hcntG).symm.trans (henc.trans hencH))
      nlinarith
    · have hnat_eq : p ^ 2 + p + 2 = p + 2 := Nat.cast_injective
        ((Group.hasCentralizerCount_iff_encard.mp hcntG).symm.trans (henc.trans hencH))
      nlinarith
  have hk3 : k = 3 := by omega
  have htop_map : H.map π = ⊤ :=
    Subgroup.eq_top_of_card_eq (H.map π) (hk_eq.trans (hk3 ▸ hcard.symm))
  have hsup : H ⊔ Subgroup.center G = ⊤ := by
    have hcomap := congrArg (Subgroup.comap π) htop_map
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
  exact Group.isIsoclinic_of_sup_center_eq_top hsup

/-- Natural-number cardinality form for a non-abelian subgroup `H` of a group `G` with
`Nat.card (G ⧸ Subgroup.center G) = p ^ 3` (`p` prime): both `Group.centSet G` and
`Group.centSet H` are finite, so `(Group.centSet G).ncard = (Group.centSet H).ncard` implies
`Group.IsIsoclinic G H`. -/
theorem prop_prime_cube_quotient_subgroup_isIsoclinic_ncard {G : Type*} [Group G]
    (H : Subgroup G) (hH : ¬ IsMulCommutative H) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 3)
    (hncard : (Group.centSet G).ncard = (Group.centSet H).ncard) :
    Group.IsIsoclinic G H := by
  have hfinQ : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  have hCA : Group.IsCAGroup G := Group.isCAGroup_of_natCard_quotient_center_eq_prime_cube hp hcard
  have hfinG : (Group.centSet G).Finite := finite_centSet_of_finite_quotient_center
  have : Finite (H ⧸ Subgroup.center H) :=
    Finite.of_equiv _ (Group.quotientCenterMulEquivOfIsCAGroup hCA hH).symm.toEquiv
  have hfinH : (Group.centSet H).Finite := finite_centSet_of_finite_quotient_center
  have henc : (Group.centSet G).encard = (Group.centSet H).encard := by
    rw [← hfinG.cast_ncard_eq, ← hfinH.cast_ncard_eq, hncard]
  exact prop_prime_cube_quotient_subgroup_isIsoclinic H hH hp hcard henc

end PrimeAndMaximalCriteria

end Papers.arxiv_2305_17621
