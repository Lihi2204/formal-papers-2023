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

public import PaperLib.GroupTheory.Centralizer.Extraspecial
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic

import PaperLib.GroupTheory.Centralizer.MetacyclicQuotient
import PaperLib.GroupTheory.Centralizer.SmallCount
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Section 3 (Part 3): Conjugate Type $(p, 1)$, Extraspecial Rigidity, and Small-Count Isoclinism

Formalization of the prime conjugate-type, extraspecial rigidity, $C_p \times C_p$ central
quotient, $4$-centralizer, nilpotent small-count, and $5$-centralizer isoclinism results from
Section 3 of S. J. Baishya, *On groups with same number of centralizers* (`arXiv:2305.17621`),
`main.tex` (lines 408–499).

All declarations live inside `namespace Papers.arxiv_2305_17621` and are stated directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Group.IsIsoclinic`,
`Group.HasCentralizerCount`, `Group.HasConjugateType`, `Group.IsCAGroup`, `Group.centSet`,
`Group.IsNilpotent`, `IsExtraspecialPGroup`, `TauCeti.HeisenbergGroup`, `QuaternionGroup`,
`SplitMetacyclicGroup`).

## Main declarations

* `prop_conjugate_type_prime_isIsoclinic`: finite groups of prime conjugate type `(p, 1)` with the
  same number of element centralizers are isoclinic.
* `prop_extraspecial_subgroup_eq_top_of_centSet_eq`: any subgroup of a finite extraspecial
  `p`-group having the same number of element centralizers equals the whole group.
* `prop_quotient_center_zmod_sq_isIsoclinic_heisenberg`,
  `prop_quotient_center_zmod_sq_isIsoclinic_extraspecial`,
  `cor_quotient_center_zmod_sq_isIsoclinic`: groups with central quotient `C_p × C_p` (`p` prime)
  are isoclinic to `TauCeti.HeisenbergGroup (ZMod p)` (an extraspecial group of order `p ^ 3`),
  and hence pairwise isoclinic.
* `prop_four_centralizer_isIsoclinic_quaternion`, `cor_four_centralizer_pairwise_isIsoclinic`:
  every `4`-centralizer group is isoclinic to `QuaternionGroup 2` ($Q_8$), and any two
  `4`-centralizer groups are isoclinic.
* `rem_nilpotent_small_centralizer_isIsoclinic`: any two nilpotent `n`-centralizer groups with
  `n ∈ {5, 7, 9}` are isoclinic.
* `prop_five_centralizer_isIsoclinic_metacyclic_or_extraspecial`: every `5`-centralizer group is
  isoclinic either to the split metacyclic group
  `SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu` ($m \ge 1$) or to a finite extraspecial
  `3`-group of order `27`.

## Source correspondence

`main.tex` (`arXiv:2305.17621`):

* Proposition 3.11 (`main.tex:408-411`): `prop_conjugate_type_prime_isIsoclinic`.
* Proposition 3.12 (`main.tex:419-422`): `prop_extraspecial_subgroup_eq_top_of_centSet_eq`.
* Proposition 3.13 (`main.tex:431-433`): `prop_quotient_center_zmod_sq_isIsoclinic_heisenberg`,
  `prop_quotient_center_zmod_sq_isIsoclinic_extraspecial`.
* Corollary 3.14 (`main.tex:442-444`): `cor_quotient_center_zmod_sq_isIsoclinic`.
* Proposition 3.15 (`main.tex:457-459`) and prose (`main.tex:455`):
  `prop_four_centralizer_isIsoclinic_quaternion`, `cor_four_centralizer_pairwise_isIsoclinic`.
* Section 3 nilpotent remark (`main.tex:490`; also Section 1, `main.tex:82`):
  `rem_nilpotent_small_centralizer_isIsoclinic`.
* Proposition 3.18 (`main.tex:493-495`):
  `prop_five_centralizer_isIsoclinic_metacyclic_or_extraspecial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_17621

open scoped commutatorElement IsMulCommutative

/-! ### 1. Conjugate Type $(p, 1)$, Extraspecial Rigidity, and $C_p \times C_p$ Quotients -/

section ConjugateTypeAndExtraspecial

private lemma eq_of_centralizerCount_formula_eq {p m₁ m₂ : ℕ} (hp : p.Prime)
    (h : 1 + (p ^ (2 * m₁) - 1) / (p - 1) = 1 + (p ^ (2 * m₂) - 1) / (p - 1)) : m₁ = m₂ := by
  have hdiv : (p ^ (2 * m₁) - 1) / (p - 1) = (p ^ (2 * m₂) - 1) / (p - 1) := by omega
  have hdvd₁ : p - 1 ∣ p ^ (2 * m₁) - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 (2 * m₁)
  have hdvd₂ : p - 1 ∣ p ^ (2 * m₂) - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 (2 * m₂)
  have hsub : p ^ (2 * m₁) - 1 = p ^ (2 * m₂) - 1 := by
    rw [← Nat.div_mul_cancel hdvd₁, ← Nat.div_mul_cancel hdvd₂, hdiv]
  have hpow₁ : 1 ≤ p ^ (2 * m₁) := Nat.one_le_pow _ _ hp.pos
  have hpow₂ : 1 ≤ p ^ (2 * m₂) := Nat.one_le_pow _ _ hp.pos
  have hpow : p ^ (2 * m₁) = p ^ (2 * m₂) := by omega
  have h2m : 2 * m₁ = 2 * m₂ := Nat.pow_right_injective hp.two_le hpow
  omega

/-- If `G` and `H` are finite groups of prime conjugate type `(p, 1)` having the same number of
element centralizers, then `G` and `H` are isoclinic. -/
theorem prop_conjugate_type_prime_isIsoclinic {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hp : p.Prime) (hG : Group.HasConjugateType G p) (hH : Group.HasConjugateType H p)
    (hcard : (Group.centSet G).ncard = (Group.centSet H).ncard) :
    Group.IsIsoclinic G H := by
  have : Finite G := hG.1
  have : Finite H := hH.1
  have : Fact p.Prime := ⟨hp⟩
  have henc : (Group.centSet G).encard = (Group.centSet H).encard := by
    rw [← (Set.toFinite (Group.centSet G)).cast_ncard_eq,
      ← (Set.toFinite (Group.centSet H)).cast_ncard_eq, hcard]
  obtain ⟨E₁, _, _, hE₁, hGE₁⟩ :=
    Group.exists_isExtraspecialPGroup_isIsoclinic_of_hasConjugateType_prime hG
  obtain ⟨E₂, _, _, hE₂, hHE₂⟩ :=
    Group.exists_isExtraspecialPGroup_isIsoclinic_of_hasConjugateType_prime hH
  obtain ⟨m₁, -, -, -, hcard₁⟩ := hE₁.exists_rank_and_natCard
  obtain ⟨m₂, -, -, -, hcard₂⟩ := hE₂.exists_rank_and_natCard
  have hcnt₁ := hE₁.hasCentralizerCount hcard₁
  have hcnt₂ := hE₂.hasCentralizerCount hcard₂
  have henc_eq : (Group.centSet E₁).encard = (Group.centSet E₂).encard :=
    hGE₁.symm.encard_centSet_eq.trans (henc.trans hHE₂.encard_centSet_eq)
  have hnc_eq : 1 + (p ^ (2 * m₁) - 1) / (p - 1) = 1 + (p ^ (2 * m₂) - 1) / (p - 1) := by
    have h1 := Group.hasCentralizerCount_iff_encard.mp hcnt₁
    have h2 := Group.hasCentralizerCount_iff_encard.mp hcnt₂
    exact Nat.cast_injective (R := ℕ∞) (h1.symm.trans (henc_eq.trans h2))
  have hm : m₁ = m₂ := eq_of_centralizerCount_formula_eq hp hnc_eq
  exact hGE₁.trans ((IsExtraspecialPGroup.isIsoclinic_of_natCard_eq hE₁ hE₂
    (by rw [hcard₁, hm, hcard₂])).trans hHE₂.symm)

/-- If `G` is a finite extraspecial `p`-group (`p` prime) and `H` is a subgroup of `G` with
`(Group.centSet G).ncard = (Group.centSet H).ncard`, then `H = ⊤`. -/
theorem prop_extraspecial_subgroup_eq_top_of_centSet_eq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsExtraspecialPGroup p G) (H : Subgroup G)
    (hcard : (Group.centSet G).ncard = (Group.centSet H).ncard) :
    H = ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hGp, hGΦ, hGZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hG
  obtain ⟨m, hm1, -, -, hGcard⟩ := hG.exists_rank_and_natCard
  have hGcnt := hG.hasCentralizerCount hGcard
  have hHncard : (Group.centSet H).ncard = (Group.centSet G).ncard := hcard.symm
  have hGgt1 : 1 < (Group.centSet G).ncard := by
    rw [hGcnt.2]
    have hp2 : p ^ 2 ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp.pos (by omega)
    have hple : p ≤ p ^ (2 * m) := (by nlinarith [hp.two_le] : p ≤ p ^ 2).trans hp2
    have hdiv : 1 ≤ (p ^ (2 * m) - 1) / (p - 1) :=
      (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr (by omega)
    omega
  have hH_noncomm : ¬ IsMulCommutative H := fun hcomm ↦ by
    have h1 := (Group.hasCentralizerCount_one_iff_isMulCommutative.mpr hcomm).2
    omega
  have hZH_eq : Subgroup.center H = (Subgroup.center G).subgroupOf H := by
    have hleZ : (Subgroup.center G).subgroupOf H ≤ Subgroup.center H := fun ⟨x, _⟩ hx ↦
      Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hx y)
    refine le_antisymm ?_ hleZ
    by_contra hnot
    have hlt : (Subgroup.center G).subgroupOf H < Subgroup.center H :=
      lt_of_le_of_ne hleZ fun heq ↦ hnot heq.symm.le
    have hle1 := Group.ncard_centSet_add_one_le_centSetIn
      (hGcnt.1.subset (Group.centSetIn_subset_centSet H)) hlt
    have hle2 := Set.ncard_le_ncard (Group.centSetIn_subset_centSet H) hGcnt.1
    omega
  have hHcomm_ne_bot : _root_.commutator H ≠ ⊥ := fun hbot ↦ hH_noncomm ⟨⟨fun a b ↦
    commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hbot ▸
      _root_.commutator_def H ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))⟩⟩
  have hmap_le : (_root_.commutator H).map H.subtype ≤ Subgroup.center G := by
    rw [← hGZ, _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  have hmap_ne_bot : (_root_.commutator H).map H.subtype ≠ ⊥ := fun hbot ↦
    hHcomm_ne_bot (Subgroup.map_injective H.subtype_injective
      (hbot.trans (Subgroup.map_bot H.subtype).symm))
  have hmap_card : Nat.card ↥((_root_.commutator H).map H.subtype) = p :=
    (hp.eq_one_or_self_of_dvd _ (hcardZ ▸ Subgroup.card_dvd_of_le hmap_le)).resolve_left
      fun h1 ↦ hmap_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
  have hmap_eq_ZG : (_root_.commutator H).map H.subtype = Subgroup.center G :=
    Subgroup.eq_of_le_of_card_ge hmap_le (hcardZ.trans hmap_card.symm).le
  have hZG_le_H : Subgroup.center G ≤ H := by
    rw [← hmap_eq_ZG]; rintro _ ⟨a, _, rfl⟩; exact a.2
  have hZH_map : (Subgroup.center H).map H.subtype = Subgroup.center G := by
    rw [hZH_eq, Subgroup.map_subgroupOf_eq_of_le hZG_le_H]
  have hHcomm_eq_ZH : _root_.commutator H = Subgroup.center H :=
    Subgroup.map_injective H.subtype_injective (hmap_eq_ZG.trans hZH_map.symm)
  have hZH_card : Nat.card ↥(Subgroup.center H) = p := by
    rw [← hcardZ, ← hZH_map,
      ← Nat.card_congr (Subgroup.equivMapOfInjective _ _ H.subtype_injective).toEquiv]
  have hHp : IsPGroup p H := hGp.to_subgroup H
  have hHfrat : frattini H = _root_.commutator H := by
    refine le_antisymm ?_ hHp.commutator_le_frattini
    rw [hHcomm_eq_ZH, hHp.frattini_le_iff]
    refine ⟨(Subgroup.Normal.quotient_commutative_iff_commutator_le).mpr hHcomm_eq_ZH.le,
      fun q ↦ ?_⟩
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hZH_eq, Subgroup.mem_subgroupOf,
      Subgroup.coe_pow]
    exact hGp.pow_prime_mem_center hGΦ hGZ h.1
  have hH_extra : IsExtraspecialPGroup p H :=
    isExtraspecialPGroup_iff.mpr ⟨hHp, hHfrat, hHcomm_eq_ZH, hZH_card⟩
  obtain ⟨l, -, -, -, hHcard⟩ := hH_extra.exists_rank_and_natCard
  have hHcnt := hH_extra.hasCentralizerCount hHcard
  have hlm : l = m := eq_of_centralizerCount_formula_eq hp (hHcnt.2.symm.trans
    (hHncard.trans hGcnt.2))
  exact Subgroup.eq_top_of_card_eq H (by rw [hHcard, hlm, hGcard])

/-- Any group `G` whose central quotient `G ⧸ Subgroup.center G` is isomorphic to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` (`p` prime) is isoclinic to the Heisenberg
group `TauCeti.HeisenbergGroup (ZMod p)` of order `p ^ 3`. -/
theorem prop_quotient_center_zmod_sq_isIsoclinic_heisenberg {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime)
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    Group.IsIsoclinic G (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨eG⟩ := hQ
  obtain ⟨N, instN, hGN, hZN_le⟩ := Group.exists_isIsoclinic_center_le_commutator G
  obtain ⟨isoGN⟩ := (Group.isIsoclinic_iff _ _).mp hGN
  let eQ : N ⧸ Subgroup.center N ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    isoGN.quotCenterEquiv.symm.trans eG
  have hcommQ : IsMulCommutative (N ⧸ Subgroup.center N) :=
    ⟨⟨fun a b ↦ eQ.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hcomm_le : _root_.commutator N ≤ Subgroup.center N :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center N)).mp hcommQ
  have hcomm_eq_Z : _root_.commutator N = Subgroup.center N := le_antisymm hcomm_le hZN_le
  let u₀ : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  have hu₀_pow : ∀ u : Multiplicative (ZMod p), u₀ ^ (Multiplicative.toAdd u).val = u := fun u ↦ by
    dsimp only [u₀]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hu₀_p : u₀ ^ p = 1 := by
    dsimp only [u₀]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (eQ.symm (u₀, 1))
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (eQ.symm (1, u₀))
  have hxQ : eQ (x : N ⧸ Subgroup.center N) = (u₀, 1) := by
    rw [hx, eQ.apply_symm_apply]
  have hyQ : eQ (y : N ⧸ Subgroup.center N) = (1, u₀) := by
    rw [hy, eQ.apply_symm_apply]
  have hdecomp : ∀ g : N, ∃ (a b : ℕ) (z : N), z ∈ Subgroup.center N ∧ g = x ^ a * y ^ b * z := by
    intro g
    let a := (Multiplicative.toAdd (eQ (g : N ⧸ Subgroup.center N)).1).val
    let b := (Multiplicative.toAdd (eQ (g : N ⧸ Subgroup.center N)).2).val
    have hq_eq : ((x ^ a * y ^ b : N) : N ⧸ Subgroup.center N) = (g : N ⧸ Subgroup.center N) := by
      apply eQ.injective
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        map_mul, map_pow, map_pow, hxQ, hyQ]
      ext
      · change u₀ ^ a * 1 ^ b = (eQ (g : N ⧸ Subgroup.center N)).1
        rw [one_pow, mul_one, hu₀_pow]
      · change 1 ^ a * u₀ ^ b = (eQ (g : N ⧸ Subgroup.center N)).2
        rw [one_pow, one_mul, hu₀_pow]
    have hz : (x ^ a * y ^ b)⁻¹ * g ∈ Subgroup.center N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_eq,
        inv_mul_cancel]
    exact ⟨a, b, (x ^ a * y ^ b)⁻¹ * g, hz, (mul_inv_cancel_left (x ^ a * y ^ b) g).symm⟩
  have hcomm_z : ∀ (u z : N), z ∈ Subgroup.center N → ⁅u, z⁆ = 1 ∧ ⁅z, u⁆ = 1 := fun u z hz ↦
    ⟨commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz u),
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz u).symm⟩
  have hcomm_le_zpowers : _root_.commutator N ≤ Subgroup.zpowers ⁅x, y⁆ := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    obtain ⟨a₁, b₁, z₁, hz₁, rfl⟩ := hdecomp g₁
    obtain ⟨a₂, b₂, z₂, hz₂, rfl⟩ := hdecomp g₂
    have hl := commutatorElement_mul_left_of_commutator_le_center hcomm_le
    have hr := commutatorElement_mul_right_of_commutator_le_center hcomm_le
    have hpl := commutatorElement_pow_left_of_commutator_le_center hcomm_le
    have hpr := commutatorElement_pow_right_of_commutator_le_center hcomm_le
    rw [hl, (hcomm_z _ z₁ hz₁).2, mul_one, hr, (hcomm_z _ z₂ hz₂).1, mul_one,
      hl, hr, hr, hpl, hpr, commutatorElement_self, one_pow, one_pow, one_mul,
      hpl, hpr, hpl, hpr, hpl, hpr, commutatorElement_self, one_pow, one_pow, mul_one,
      ← commutatorElement_inv x y]
    refine mul_mem (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _) ?_
    exact Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _) _
  have hxpZ : x ^ p ∈ Subgroup.center N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    apply eQ.injective
    rw [map_pow, map_one, hxQ]
    ext
    · change u₀ ^ p = 1; exact hu₀_p
    · change (1 : Multiplicative (ZMod p)) ^ p = 1; exact one_pow p
  have hxy_pow : ⁅x, y⁆ ^ p = 1 := by
    rw [← commutatorElement_pow_left_of_commutator_le_center hcomm_le,
      (hcomm_z y (x ^ p) hxpZ).2]
  have hcardQ : Nat.card (N ⧸ Subgroup.center N) = p ^ 2 := by
    rw [Nat.card_congr eQ.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, sq]
  have hfinQ : Finite (N ⧸ Subgroup.center N) :=
    Finite.of_equiv _ eQ.symm.toEquiv
  have hxy_ne : ⁅x, y⁆ ≠ 1 := by
    intro h1
    have hbot : _root_.commutator N = ⊥ := le_bot_iff.mp <|
      hcomm_le_zpowers.trans (by rw [h1, Subgroup.zpowers_one_eq_bot])
    have hNcomm : IsMulCommutative N := ⟨⟨fun a b ↦
      commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hbot ▸
        _root_.commutator_def N ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))⟩⟩
    have hsub : Subsingleton (N ⧸ Subgroup.center N) :=
      QuotientGroup.subsingleton_iff.mpr (@Subgroup.center_eq_top N _ hNcomm)
    have hle1 : Nat.card (N ⧸ Subgroup.center N) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    rw [hcardQ] at hle1
    nlinarith [hp.two_le]
  have hzpow_eq : Subgroup.zpowers ⁅x, y⁆ = Subgroup.center N := le_antisymm
    (Subgroup.zpowers_le.mpr (hcomm_le (_root_.commutator_def N ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))))
    (hcomm_eq_Z ▸ hcomm_le_zpowers)
  have hcardZ : Nat.card ↥(Subgroup.center N) = p := by
    rw [← hzpow_eq, Nat.card_zpowers, orderOf_eq_prime hxy_pow hxy_ne]
  have hfinZ : Finite ↥(Subgroup.center N) :=
    Nat.finite_of_card_ne_zero (hcardZ.trans_ne hp.ne_zero)
  have hfinN : Finite N := Finite.of_subgroup_quotient (Subgroup.center N)
  have hcardN : Nat.card N = p ^ 3 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center N), hcardQ, hcardZ]
    ring
  have hN_noncomm : ¬ IsMulCommutative N := fun hcomm ↦ hxy_ne <|
    commutatorElement_eq_one_iff_mul_comm.mpr (@mul_comm' N _ hcomm x y)
  have hN_extra : IsExtraspecialPGroup p N :=
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcardN).mpr hN_noncomm
  have hHcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  exact Group.IsIsoclinic.trans hGN (IsExtraspecialPGroup.isIsoclinic_of_natCard_eq hN_extra
    isExtraspecialPGroup_heisenbergGroup_zmod (hcardN.trans hHcard.symm))

/-- Any group `G` whose central quotient `G ⧸ Subgroup.center G` is isomorphic to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` (`p` prime) is isoclinic to a finite
extraspecial `p`-group of order `p ^ 3`. -/
theorem prop_quotient_center_zmod_sq_isIsoclinic_extraspecial {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime)
    (hQ : Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    ∃ (E : Type) (_ : Group E) (_ : Finite E),
      IsExtraspecialPGroup p E ∧ Nat.card E = p ^ 3 ∧ Group.IsIsoclinic G E := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨TauCeti.HeisenbergGroup (ZMod p), inferInstance, inferInstance,
    isExtraspecialPGroup_heisenbergGroup_zmod, ?_,
    prop_quotient_center_zmod_sq_isIsoclinic_heisenberg hp hQ⟩
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]

/-- Any two groups `G` and `H` whose central quotients are both isomorphic to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)` (`p` prime) are isoclinic. -/
theorem cor_quotient_center_zmod_sq_isIsoclinic {G H : Type*} [Group G] [Group H] {p : ℕ}
    (hp : p.Prime)
    (hG : Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p)))
    (hH : Nonempty (H ⧸ Subgroup.center H ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    Group.IsIsoclinic G H :=
  (prop_quotient_center_zmod_sq_isIsoclinic_heisenberg hp hG).trans
    (prop_quotient_center_zmod_sq_isIsoclinic_heisenberg hp hH).symm

end ConjugateTypeAndExtraspecial

/-! ### 2. $4$-Centralizer, Nilpotent Small-Count, and $5$-Centralizer Isoclinism -/

section SmallCountIsoclinism

/-- Every `4`-centralizer group `G` is isoclinic to the quaternion group `QuaternionGroup 2`
($Q_8$). -/
theorem prop_four_centralizer_isIsoclinic_quaternion {G : Type*} [Group G]
    (hG : Group.HasCentralizerCount G 4) :
    Group.IsIsoclinic G (QuaternionGroup 2) := by
  have hQ : Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    Group.nonempty_quotient_center_mulEquiv_of_hasCentralizerCount_four hG
  have hGH : Group.IsIsoclinic G (TauCeti.HeisenbergGroup (ZMod 2)) :=
    prop_quotient_center_zmod_sq_isIsoclinic_heisenberg Nat.prime_two hQ
  have hHQ : Group.IsIsoclinic (TauCeti.HeisenbergGroup (ZMod 2)) (QuaternionGroup 2) := by
    have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod 2)) = Nat.card (QuaternionGroup 2) := by
      rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, Nat.card_eq_fintype_card,
        QuaternionGroup.card]
      decide
    exact IsExtraspecialPGroup.isIsoclinic_of_natCard_eq
      isExtraspecialPGroup_heisenbergGroup_zmod isExtraspecialPGroup_two_quaternionGroup_two hcard
  exact hGH.trans hHQ

/-- Any two `4`-centralizer groups `G` and `H` are isoclinic. -/
theorem cor_four_centralizer_pairwise_isIsoclinic {G H : Type*} [Group G] [Group H]
    (hG : Group.HasCentralizerCount G 4) (hH : Group.HasCentralizerCount H 4) :
    Group.IsIsoclinic G H :=
  (prop_four_centralizer_isIsoclinic_quaternion hG).trans
    (prop_four_centralizer_isIsoclinic_quaternion hH).symm

private lemma exists_mem_quotientCentSet_of_ne_one {H : Type*} [Group H]
    {q : H ⧸ Subgroup.center H} (hq : q ≠ 1) :
    ∃ K ∈ Group.quotientCentSet H, q ∈ K := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgZ : g ∉ Subgroup.center H := fun hz ↦ hq ((QuotientGroup.eq_one_iff g).mpr hz)
  have hne : Subgroup.centralizer ({g} : Set H) ≠ ⊤ := fun htop ↦
    hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))
  exact ⟨(Subgroup.centralizer {g}).map (QuotientGroup.mk' (Subgroup.center H)),
    Group.mem_quotientCentSet_iff.mpr ⟨_, ⟨g, rfl⟩, hne, rfl⟩,
    Subgroup.mem_map_of_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩

private lemma isPGroup_quotient_center_of_isNilpotent_isCAGroup {H : Type*} [Group H] [Finite H]
    (hCA : Group.IsCAGroup H) (hnon : ¬ IsMulCommutative H)
    [Group.IsNilpotent (H ⧸ Subgroup.center H)] :
    IsPGroup (Nat.card (H ⧸ Subgroup.center H)).minFac (H ⧸ Subgroup.center H) := by
  let Q := H ⧸ Subgroup.center H
  have hnc : ¬ IsCyclic Q := fun _ ↦ hnon (isMulCommutative_of_isCyclic_quotient_center_self H)
  have hQ_gt1 : 1 < Nat.card Q := by
    have hpos : 0 < Nat.card Q := Nat.card_pos
    by_contra hle
    have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc inferInstance
  let p := (Nat.card Q).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnotP
  let a := (Nat.card Q).factorization p
  let m := Nat.card Q / p ^ a
  have hpa_dvd : p ^ a ∣ Nat.card Q := Nat.ordProj_dvd (Nat.card Q) p
  have hm_mul : p ^ a * m = Nat.card Q := Nat.mul_div_cancel' hpa_dvd
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hnotP <|
    IsPGroup.of_card (p := p) (n := a) (by change Nat.card Q = p ^ a; rw [← hm_mul, hm1, mul_one])
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hm_mul
    exact Nat.card_pos.ne' hm_mul.symm
  have hm_gt1 : 1 < m := by omega
  let r := m.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hr_dvd_m : r ∣ m := Nat.minFac_dvd m
  have hr_dvd_Q : r ∣ Nat.card Q := dvd_trans hr_dvd_m ⟨p ^ a, by rw [mul_comm, hm_mul]⟩
  have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp Nat.card_pos.ne'
  have hrp : r ≠ p := fun heq ↦ hp_ndvd_m (heq ▸ hr_dvd_m)
  obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card' (G := Q) p (Nat.minFac_dvd (Nat.card Q))
  obtain ⟨y₀, hy₀⟩ := exists_prime_orderOf_dvd_card' (G := Q) r hr_dvd_Q
  have hx₀1 : x₀ ≠ 1 := fun h ↦ hp.ne_one (by rw [← hx₀, h, orderOf_one])
  have hy₀1 : y₀ ≠ 1 := fun h ↦ hr.ne_one (by rw [← hy₀, h, orderOf_one])
  obtain ⟨A, hA, hx₀A⟩ := exists_mem_quotientCentSet_of_ne_one hx₀1
  have hcop_mem : ∀ u v : Q, u ≠ 1 → v ≠ 1 → Nat.Coprime (orderOf u) (orderOf v) →
      u ∈ A → v ∈ A := by
    intro u v hu1 hv1 hcop huA
    have hcomm : Commute u v := Group.IsNilpotent.commute_of_orderOf_coprime hcop
    have hu_gt1 : 1 < orderOf u := lt_of_le_of_ne (orderOf_pos u)
      (fun h ↦ hu1 (orderOf_eq_one_iff.mp h.symm))
    have hv_gt1 : 1 < orderOf v := lt_of_le_of_ne (orderOf_pos v)
      (fun h ↦ hv1 (orderOf_eq_one_iff.mp h.symm))
    have hord_uv : orderOf (u * v) = orderOf u * orderOf v :=
      hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop
    have huv1 : u * v ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord_uv; nlinarith
    obtain ⟨K, hK, huvK⟩ := exists_mem_quotientCentSet_of_ne_one huv1
    have hpow_eq : (u * v) ^ orderOf v = u ^ orderOf v := by
      rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
    have hpow_ne1 : u ^ orderOf v ≠ 1 := fun h1 ↦ by
      have hdvd : orderOf u ∣ orderOf v := orderOf_dvd_iff_pow_eq_one.mpr h1
      have h1' : orderOf u = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
      omega
    have hAK : A = K := by_contra fun hne ↦ hpow_ne1 <| Subgroup.mem_bot.mp <|
      Group.pairwise_inf_eq_bot_quotientCentSet hCA hA hK hne ▸
        ⟨A.pow_mem huA _, hpow_eq ▸ K.pow_mem huvK _⟩
    have huvA : u * v ∈ A := hAK ▸ huvK
    simpa using A.mul_mem (A.inv_mem huA) huvA
  have hcop_pr : p.Coprime r := hp.coprime_iff_not_dvd.mpr fun h ↦
    hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  have hy₀A : y₀ ∈ A := hcop_mem x₀ y₀ hx₀1 hy₀1 (by rw [hx₀, hy₀]; exact hcop_pr) hx₀A
  have hA_top : A = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    let d := orderOf g
    have hd0 : d ≠ 0 := (orderOf_pos g).ne'
    let k := p ^ (d.factorization p)
    let t := d / k
    have hkt : k * t = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    have hp_ndvd_t : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hd0
    have hcop_kt : Nat.Coprime k t := (hp.coprime_iff_not_dvd.mpr hp_ndvd_t).pow_left _
    have hgk_mem : g ^ k ∈ A := by
      by_cases h1 : g ^ k = 1
      · exact h1 ▸ A.one_mem
      · have hord_dvd : orderOf (g ^ k) ∣ t := orderOf_dvd_iff_pow_eq_one.mpr <| by
          rw [← pow_mul, hkt]; exact pow_orderOf_eq_one g
        have hcop_x : Nat.Coprime (orderOf x₀) (orderOf (g ^ k)) := by
          rw [hx₀]
          exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_t).coprime_dvd_right hord_dvd
        exact hcop_mem x₀ (g ^ k) hx₀1 h1 hcop_x hx₀A
    have hgt_mem : g ^ t ∈ A := by
      by_cases h1 : g ^ t = 1
      · exact h1 ▸ A.one_mem
      · have hord_dvd : orderOf (g ^ t) ∣ k := orderOf_dvd_iff_pow_eq_one.mpr <| by
          rw [← pow_mul, mul_comm, hkt]; exact pow_orderOf_eq_one g
        have hcop_y : Nat.Coprime (orderOf y₀) (orderOf (g ^ t)) := by
          rw [hy₀]
          exact (hcop_pr.symm.pow_right _).coprime_dvd_right hord_dvd
        exact hcop_mem y₀ (g ^ t) hy₀1 h1 hcop_y hy₀A
    have hbez : (1 : ℤ) = (k : ℤ) * Nat.gcdA k t + (t : ℤ) * Nat.gcdB k t := by
      have h := Nat.gcd_eq_gcd_ab k t
      rw [hcop_kt.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hg_eq : g = (g ^ k) ^ Nat.gcdA k t * (g ^ t) ^ Nat.gcdB k t := by
      calc g = g ^ (1 : ℤ) := (zpow_one g).symm
        _ = g ^ ((k : ℤ) * Nat.gcdA k t + (t : ℤ) * Nat.gcdB k t) := by rw [hbez]
        _ = (g ^ (k : ℤ)) ^ Nat.gcdA k t * (g ^ (t : ℤ)) ^ Nat.gcdB k t := by
              rw [zpow_add, zpow_mul, zpow_mul]
        _ = (g ^ k) ^ Nat.gcdA k t * (g ^ t) ^ Nat.gcdB k t := by
              rw [zpow_natCast, zpow_natCast]
    rw [hg_eq]
    exact A.mul_mem (A.zpow_mem hgk_mem _) (A.zpow_mem hgt_mem _)
  have hlt := (Group.card_bounds_of_mem_quotientCentSet hA).2.1
  rw [hA_top, Subgroup.card_top] at hlt
  exact lt_irrefl _ hlt

private lemma nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup {G : Type*} [Group G]
    [Group.IsNilpotent G] {p : ℕ} (hp : p.Prime) (hCA : Group.IsCAGroup G)
    (hG : Group.HasCentralizerCount G (p + 2)) :
    Nonempty (G ⧸ Subgroup.center G ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ :=
    Group.exists_finite_isIsoclinic_of_finite_centSet hG.finite_centSet
  have hCA_H : Group.IsCAGroup H := hiso.isCAGroup_iff.mp hCA
  have hH : Group.HasCentralizerCount H (p + 2) := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (Group.isIsoclinic_iff _ _).mp hiso
  have : Group.IsNilpotent (H ⧸ Subgroup.center H) :=
    Group.nilpotent_of_mulEquiv eIso.quotCenterEquiv
  let Q := H ⧸ Subgroup.center H
  have hH_non : ¬ IsMulCommutative H := fun hcomm ↦ by
    have h1 := (Group.hasCentralizerCount_one_iff_isMulCommutative.mpr hcomm).2
    have h2 := hH.2
    have := hp.two_le
    omega
  have hnc : ¬ IsCyclic Q := fun _ ↦ hH_non (isMulCommutative_of_isCyclic_quotient_center_self H)
  have hQ_gt1 : 1 < Nat.card Q := by
    have hpos : 0 < Nat.card Q := Nat.card_pos
    by_contra hle
    have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hnc inferInstance
  let r := (Nat.card Q).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hQr : IsPGroup r Q := isPGroup_quotient_center_of_isNilpotent_isCAGroup hCA_H hH_non
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk_eq⟩ := hQr.exists_card_eq
  have hp4 : 4 ≤ p + 2 := by have := hp.two_le; omega
  have hsum := Group.sum_natCard_quotientCentSet_eq hCA_H hH hp4
  have hr_dvd_sum : r ∣ ∑ K ∈ (Group.ncard_quotientCentSet_eq_sub_one hH).1.toFinset,
      Nat.card ↥K := Finset.dvd_sum fun K hK ↦ by
    have hKmem := (Set.Finite.mem_toFinset _).mp hK
    obtain ⟨hK2, _, hKdvd⟩ := Group.card_bounds_of_mem_quotientCentSet hKmem
    rw [hk_eq] at hKdvd
    obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hr).mp hKdvd
    have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hj_eq; omega
    exact hj_eq ▸ dvd_pow_self r hj_ne0
  have hr_dvd_p : r ∣ p := by
    have hsub : p + 2 - 2 = p := by omega
    rw [hsub] at hsum
    exact (Nat.dvd_add_right (Nat.minFac_dvd (Nat.card Q))).mp (hsum.symm ▸ hr_dvd_sum)
  have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hr_dvd_p
  rw [hrp] at hk_eq
  obtain ⟨H₁, _, hq_eq, ha₁_ge2, hr₁_ge2, ha₁_le, hr₁_le, _, _, _⟩ :=
    Group.exists_max_natCard_quotientCentSet hCA_H hH hp4
  have hdiv_eq_p : ∀ x : ℕ, x ∣ p ^ k → 2 ≤ x → x ≤ p → x = p := by
    intro x hdvd hx2 hxp
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hj; omega
    have hj_le1 : j ≤ 1 := by
      by_contra hgt
      have hle : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      nlinarith [hp.two_le]
    have hj1 : j = 1 := by omega
    rw [hj, hj1, pow_one]
  have ha₁_p : Nat.card ↥H₁ = p :=
    hdiv_eq_p _ ⟨Nat.card Q / Nat.card ↥H₁, hk_eq.symm.trans hq_eq⟩ ha₁_ge2 (by omega)
  have hr₁_p : Nat.card (H ⧸ Subgroup.center H) / Nat.card ↥H₁ = p :=
    hdiv_eq_p _ ⟨Nat.card ↥H₁, by rw [mul_comm, ← hq_eq]; exact hk_eq.symm⟩ hr₁_ge2 (by omega)
  have hQ_sq : Nat.card Q = p ^ 2 := by
    change Nat.card (H ⧸ Subgroup.center H) = p ^ 2
    rw [hq_eq, hr₁_p, ha₁_p, sq]
  have : Fact p.Prime := ⟨hp⟩
  have hQ_comm : IsMulCommutative Q := by
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
    have hZ_ne : Subgroup.center Q ≠ ⊥ := Group.IsNilpotent.center_ne_bot Q
    have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center Q) :=
      Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot _).mpr hZ_ne)
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center Q)
    have hdvd : Nat.card (Q ⧸ Subgroup.center Q) ∣ p ^ 2 := ⟨_, hQ_sq.symm.trans hmul⟩
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hj_ne2 : j ≠ 2 := fun h2 ↦ by
      rw [h2] at hj_eq; rw [hQ_sq, hj_eq] at hmul
      have hZ1 : Nat.card ↥(Subgroup.center Q) = 1 :=
        Nat.mul_left_cancel (pow_pos hp.pos 2) (hmul.symm.trans (mul_one _).symm)
      omega
    have hj_le1 : j ≤ 1 := by omega
    have hcyc_QZ : IsCyclic (Q ⧸ Subgroup.center Q) := by
      interval_cases j
      · have : Subsingleton (Q ⧸ Subgroup.center Q) :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [hj_eq, pow_zero])
        infer_instance
      · exact isCyclic_of_prime_card (hj_eq.trans (pow_one p))
    exact isMulCommutative_of_isCyclic_quotient_center_self Q
  have hpow : ∀ q : Q, q ^ p = 1 := fun q ↦ by
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp (hQ_sq ▸ orderOf_dvd_natCard q)
    have hj_ne2 : j ≠ 2 := fun h2 ↦ hnc <| isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨q, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hj_eq, h2, hQ_sq])⟩
    exact orderOf_dvd_iff_pow_eq_one.mp
      (by rw [hj_eq]; simpa using pow_dvd_pow p (by omega : j ≤ 1))
  obtain ⟨eFin⟩ := Group.nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one hQ_sq hpow
  let e2 : Multiplicative (Fin 2 → ZMod p) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    { toFun := fun v ↦ (Multiplicative.ofAdd (v.toAdd 0), Multiplicative.ofAdd (v.toAdd 1))
      invFun := fun ab ↦ Multiplicative.ofAdd ![ab.1.toAdd, ab.2.toAdd]
      left_inv := fun v ↦ Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl
      map_mul' := fun _ _ ↦ Prod.ext rfl rfl }
  exact ⟨(eIso.quotCenterEquiv.trans eFin).trans e2⟩

/-- Any two nilpotent `n`-centralizer groups with `n ∈ {5, 7, 9}` are isoclinic (each has central
quotient isomorphic to `C_p × C_p` for `p = n - 2 ∈ {3, 5, 7}`). -/
theorem rem_nilpotent_small_centralizer_isIsoclinic {G H : Type*} [Group G] [Group H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] {n : ℕ} (hn : n = 5 ∨ n = 7 ∨ n = 9)
    (hG : Group.HasCentralizerCount G n) (hH : Group.HasCentralizerCount H n) :
    Group.IsIsoclinic G H := by
  have hn9 : n ≤ 9 := by omega
  have hCA_G : Group.IsCAGroup G := Group.isCAGroup_of_hasCentralizerCount_le_nine hG hn9
  have hCA_H : Group.IsCAGroup H := Group.isCAGroup_of_hasCentralizerCount_le_nine hH hn9
  rcases hn with rfl | rfl | rfl
  · exact cor_quotient_center_zmod_sq_isIsoclinic Nat.prime_three
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup Nat.prime_three hCA_G hG)
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup Nat.prime_three hCA_H hH)
  · exact cor_quotient_center_zmod_sq_isIsoclinic Nat.prime_five
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup Nat.prime_five hCA_G hG)
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup Nat.prime_five hCA_H hH)
  · have hp7 : Nat.Prime 7 := by decide
    exact cor_quotient_center_zmod_sq_isIsoclinic hp7
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup hp7 hCA_G hG)
      (nonempty_quotient_center_zmod_sq_of_isNilpotent_isCAGroup hp7 hCA_H hH)

private def parityModTwo {m : ℕ} (hm : 1 ≤ m) : ZMod (2 ^ m) →+* ZMod 2 :=
  ZMod.castHom (dvd_pow_self 2 (by omega : m ≠ 0)) (ZMod 2)

private lemma neg_one_zpow_cast_eq {m : ℕ} (hm : 1 ≤ m) (j : ZMod (2 ^ m)) :
    (((-1 : (ZMod 3)ˣ) ^ (ZMod.cast j : ℤ) : (ZMod 3)ˣ) : ZMod 3) =
      if parityModTwo hm j = 0 then 1 else -1 := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  rw [ZMod.cast_eq_val, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  have hcast : parityModTwo hm j = (j.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    simp [parityModTwo]
  simp only [hcast, ZMod.natCast_eq_zero_iff]
  by_cases h2 : 2 ∣ j.val
  · obtain ⟨q, hq⟩ := h2
    simp [hq, pow_mul]
  · have hodd : Odd j.val := Nat.not_even_iff_odd.mp fun ⟨q, hq⟩ ↦ h2 ⟨q, by omega⟩
    simp [h2, hodd.neg_one_pow]

private lemma isIsoclinic_splitMetacyclic_three_twoPow_dihedralGroup_three {m : ℕ} (hm : 1 ≤ m)
    (hu : (-1 : (ZMod 3)ˣ) ^ (2 ^ m) = 1) :
    Group.IsIsoclinic (SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu) (DihedralGroup 3) := by
  have h1 : parityModTwo hm (1 : ZMod (2 ^ m)) ≠ 0 := by rw [map_one]; decide
  let φ : SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu →* DihedralGroup 3 :=
    { toFun := fun g ↦
        if parityModTwo hm (Multiplicative.toAdd g.right) = 0 then
          DihedralGroup.r (Multiplicative.toAdd g.left)
        else
          DihedralGroup.sr (-Multiplicative.toAdd g.left)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        have hleft :
            Multiplicative.toAdd (g₁ * g₂).left =
              Multiplicative.toAdd g₁.left +
                (if parityModTwo hm (Multiplicative.toAdd g₁.right) = 0 then (1 : ZMod 3) else -1) *
                  Multiplicative.toAdd g₂.left := by
          simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd]
          rw [neg_one_zpow_cast_eq hm]
        have hright :
            parityModTwo hm (Multiplicative.toAdd (g₁ * g₂).right) =
              parityModTwo hm (Multiplicative.toAdd g₁.right) +
                parityModTwo hm (Multiplicative.toAdd g₂.right) := by
          simp only [SemidirectProduct.mul_right, toAdd_mul, map_add]
        rw [hright, hleft]
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases hz2 (parityModTwo hm (Multiplicative.toAdd g₁.right)) with ha | ha <;>
          rcases hz2 (parityModTwo hm (Multiplicative.toAdd g₂.right)) with hb | hb <;>
          simp only [ha, hb, add_zero, zero_add, h11, h10, ↓reduceIte, one_mul, neg_one_mul,
            DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr] <;>
          congr 1 <;> ring }
  have hsurj : Function.Surjective φ := by
    rintro (i | i)
    · refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd i), ?_⟩
      simp [φ]
    · refine ⟨⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩, ?_⟩
      simp [φ]
  have hker : φ.ker = Subgroup.center (SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hφ y
      have hker_coords : parityModTwo hm (Multiplicative.toAdd g.right) = 0 ∧
          Multiplicative.toAdd g.left = 0 := by
        change (if parityModTwo hm (Multiplicative.toAdd g.right) = 0 then
            DihedralGroup.r (Multiplicative.toAdd g.left)
          else
            DihedralGroup.sr (-Multiplicative.toAdd g.left)) = DihedralGroup.r 0 at hφ
        split_ifs at hφ with hp0
        exact ⟨hp0, DihedralGroup.r.inj hφ⟩
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (mul_comm _ _)
      simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
        neg_one_zpow_cast_eq hm, hker_coords.1, hker_coords.2, ↓reduceIte, one_mul, zero_add,
        mul_zero, add_zero]
    · intro hg
      have hcomm_a := congrArg
        (fun z : SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu ↦ Multiplicative.toAdd z.left)
        (hg (SplitMetacyclicGroup.a 3 (2 ^ m) (-1) hu))
      simp only [SemidirectProduct.mul_left, SplitMetacyclicGroup.left_a,
        SplitMetacyclicGroup.right_a, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
        toAdd_ofAdd, toAdd_one, ZMod.cast_zero, zpow_zero, Units.val_one, one_mul, mul_one,
        neg_one_zpow_cast_eq hm] at hcomm_a
      have hp0 : parityModTwo hm (Multiplicative.toAdd g.right) = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hcomm_a
        have hneg : (1 : ZMod 3) = -1 := by linear_combination hcomm_a
        exact absurd hneg (by decide)
      have hcomm_s := congrArg
        (fun z : SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu ↦ Multiplicative.toAdd z.left)
        (hg (SplitMetacyclicGroup.s 3 (2 ^ m) (-1) hu))
      simp only [SemidirectProduct.mul_left, SplitMetacyclicGroup.left_s,
        SplitMetacyclicGroup.right_s, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
        toAdd_ofAdd, toAdd_one, neg_one_zpow_cast_eq hm, hp0, h1, ↓reduceIte, mul_zero, add_zero,
        zero_add, neg_one_mul] at hcomm_s
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      have hl0 : Multiplicative.toAdd g.left = 0 := by
        calc Multiplicative.toAdd g.left
            = ((2 : ZMod 3) * 2) * Multiplicative.toAdd g.left := by rw [h22, one_mul]
          _ = 2 * (Multiplicative.toAdd g.left + Multiplicative.toAdd g.left) := by ring
          _ = 2 * (-Multiplicative.toAdd g.left + Multiplicative.toAdd g.left) := by rw [hcomm_s]
          _ = 0 := by simp
      simp [φ, hp0, hl0]
  have eQ :
      SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu ⧸
        Subgroup.center (SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu) ≃*
        DihedralGroup 3 :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact Group.isIsoclinic_dihedralGroup_three_of_quotient_center_dihedralGroup_three ⟨eQ⟩

/-- Every `5`-centralizer group `G` is isoclinic either to a split metacyclic group
`SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu` ($C_3 \rtimes C_{2^m}$, $m \ge 1$) or to a
finite extraspecial `3`-group of order `27`. -/
theorem prop_five_centralizer_isIsoclinic_metacyclic_or_extraspecial {G : Type*} [Group G]
    (hG : Group.HasCentralizerCount G 5) :
    (∃ (m : ℕ) (_ : 1 ≤ m) (hu : (-1 : (ZMod 3)ˣ) ^ (2 ^ m) = 1),
        Group.IsIsoclinic G (SplitMetacyclicGroup 3 (2 ^ m) (-1 : (ZMod 3)ˣ) hu)) ∨
      (∃ (E : Type) (_ : Group E) (_ : Finite E),
        IsExtraspecialPGroup 3 E ∧ Nat.card E = 27 ∧ Group.IsIsoclinic G E) := by
  rcases Group.quotient_center_of_hasCentralizerCount_five hG with hD3 | hC3
  · left
    refine ⟨1, le_rfl, by decide, ?_⟩
    exact (Group.isIsoclinic_dihedralGroup_three_of_quotient_center_dihedralGroup_three hD3).trans
      (isIsoclinic_splitMetacyclic_three_twoPow_dihedralGroup_three (m := 1) le_rfl
        (by decide)).symm
  · right
    exact prop_quotient_center_zmod_sq_isIsoclinic_extraspecial Nat.prime_three hC3

end SmallCountIsoclinism

end Papers.arxiv_2305_17621
