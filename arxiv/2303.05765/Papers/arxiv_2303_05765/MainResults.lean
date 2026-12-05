module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2303_05765.CenterByCenterTransfer
public import Papers.arxiv_2303_05765.VPExtensions

import Mathlib.Tactic.Group

/-!
# Main Subgroup, Exponent, and Sylow Theorems for the Varietal $\tilde{B_0}$-Invariant

This module formalizes all main results in Section 2 of Z. Araghi Rostami, M. Parvizi, and
P. Niroomand, *Subgroup Theorems for the $\tilde{B_0}$-invariant of groups* (`arXiv:2303.05765`),
proved under standard Lean axioms:

1. **Marginal VP quotient surjection and embedding**:
   `exists_surjective_hom_bogomolovInvariant_to_verbalSubgroup_inf` and
   `exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf`.
2. **Center-by-center subgroup theorem and corollaries**:
   For `w` an outer commutator word supported in `< r` and `V = {centerByCenterWord r w}`,
   `exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index` (together with its internal
   `B`-form `exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index_in_B`), the Sylow
   specialization `exists_subgroup_bogomolovInvariant_sylow_mulEquiv_commutator_sylow`, the
   coprime-order specialization
   `exists_subgroup_bogomolovInvariant_mulEquiv_commutator_coprimeOrder`,
   and the exponent divisibility bounds
   `exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant` and
   `exponent_commutator_dvd_index_of_isCyclic`.
3. **Sylow decomposition for direct products and finite nilpotent groups**:
   For any (possibly infinite) set `V` of outer commutator words,
   `sylow_bogomolovInvariant_prod_mulEquiv`,
   `sylow_bogomolovInvariant_mulEquiv_of_isNilpotent`, and
   `subsingleton_bogomolovInvariant_of_forall_sylow`.

## Main declarations

* `Papers.«arxiv-2303.05765».exists_surjective_hom_bogomolovInvariant_to_verbalSubgroup_inf`
* `Papers.«arxiv-2303.05765».exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf`
* `Papers.«arxiv-2303.05765».exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index`
* `Papers.«arxiv-2303.05765».exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index_in_B`
* `Papers.«arxiv-2303.05765».exists_subgroup_bogomolovInvariant_sylow_mulEquiv_commutator_sylow`
* `Papers.«arxiv-2303.05765».exists_subgroup_bogomolovInvariant_mulEquiv_commutator_coprimeOrder`
* `Papers.«arxiv-2303.05765».exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant`
* `Papers.«arxiv-2303.05765».exponent_commutator_dvd_index_of_isCyclic`
* `Papers.«arxiv-2303.05765».sylow_bogomolovInvariant_prod_mulEquiv`
* `Papers.«arxiv-2303.05765».sylow_bogomolovInvariant_mulEquiv_of_isNilpotent`
* `Papers.«arxiv-2303.05765».subsingleton_bogomolovInvariant_of_forall_sylow`

## Source correspondence

* `main.tex` lines 119–142 (`\label{l3.1}`, `\label{c3.2}`).
* `main.tex` lines 149–181 (`\label{t3.4}`, `\label{c3.5}`,
  `\label{c3.6}`, `\label{c3.7}`).
* `main.tex` lines 185–206 (`\label{l3.8}`, `\label{l3.9}`,
  `\label{c3.10}`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

universe u v

/-! ### 1. Marginal VP Quotient Surjection and Finite Embedding -/

section MarginalVPQuotient

/-- If `A` is a marginal VP subgroup of `H` with `H ⧸ A ≃* G`, then `Group.verbalSubgroup H V ⊓ A`
is a homomorphic image of `bogomolovInvariant V G`. -/
theorem exists_surjective_hom_bogomolovInvariant_to_verbalSubgroup_inf
    {V : Set (FreeGroup ℕ)} {G H : Type*} [Group G] [Group H]
    {A : Subgroup H} [A.Normal] (hA : IsMarginalVPSubgroup V A) (e : H ⧸ A ≃* G) :
    ∃ φ : bogomolovInvariant V G →* ↥(Group.verbalSubgroup H V ⊓ A),
      Function.Surjective φ := by
  obtain ⟨hAmarg, hAinter⟩ := (isMarginalVPSubgroup_iff A).mp hA
  let πH : FreeGroup H →* H := FreeGroup.lift (id : H → H)
  have hπH_surj : Function.Surjective πH := fun h ↦ ⟨FreeGroup.of h, by simp [πH]⟩
  let πG : FreeGroup H →* G := e.toMonoidHom.comp ((QuotientGroup.mk' A).comp πH)
  have hπG_surj : Function.Surjective πG :=
    e.surjective.comp ((QuotientGroup.mk'_surjective A).comp hπH_surj)
  let K := πG.ker
  have hmemK : ∀ x : FreeGroup H, x ∈ K ↔ πH x ∈ A := fun x ↦ by
    change e (QuotientGroup.mk (πH x)) = 1 ↔ πH x ∈ A
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  have hKmap : K.map πH ≤ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hmemK x).mp hx
  have hbaer_le : baerRelatorSubgroup V (FreeGroup H) K ≤ πH.ker :=
    map_baerRelatorSubgroup_le_ker V πH (hKmap.trans hAmarg)
  have hword_le : Subgroup.closure ((K : Set (FreeGroup H)) ∩ wordValueSet (FreeGroup H) V) ≤
      πH.ker := by
    rw [Subgroup.closure_le]
    rintro x ⟨hxK, hxW⟩
    have hπxA : πH x ∈ A := (hmemK x).mp hxK
    have hπxW : πH x ∈ wordValueSet H V := image_wordValueSet_subset πH V ⟨x, hxW, rfl⟩
    have hmem : πH x ∈ ({1} : Set H) := hAinter ▸ ⟨hπxA, hπxW⟩
    exact MonoidHom.mem_ker.mpr (Set.mem_singleton_iff.mp hmem)
  have hbog_le : bogomolovRelatorSubgroup V (FreeGroup H) K ≤ πH.ker :=
    sup_le hbaer_le hword_le
  let ψ : ↥(K ⊓ Group.verbalSubgroup (FreeGroup H) V) →* ↥(Group.verbalSubgroup H V ⊓ A) :=
    MonoidHom.codRestrict (πH.comp (K ⊓ Group.verbalSubgroup (FreeGroup H) V).subtype)
      (Group.verbalSubgroup H V ⊓ A)
      (fun x ↦ ⟨Group.map_verbalSubgroup_le πH V (Subgroup.mem_map_of_mem πH x.2.2),
        (hmemK x.1).mp x.2.1⟩)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨h, hhV, hhA⟩
    have hmap : h ∈ (Group.verbalSubgroup (FreeGroup H) V).map πH := by
      rwa [Group.map_verbalSubgroup_of_surjective πH hπH_surj V]
    rcases hmap with ⟨x, hxV, rfl⟩
    exact ⟨⟨x, (hmemK x).mpr hhA, hxV⟩, rfl⟩
  let liftψ : bogomolovInvariantPres V (FreeGroup H) K →* ↥(Group.verbalSubgroup H V ⊓ A) :=
    QuotientGroup.lift
      ((bogomolovRelatorSubgroup V (FreeGroup H) K).subgroupOf
        (K ⊓ Group.verbalSubgroup (FreeGroup H) V))
      ψ (fun x hx ↦ by
        rw [MonoidHom.mem_ker]
        exact Subtype.ext (MonoidHom.mem_ker.mp (hbog_le hx)))
  have hliftψ_surj : Function.Surjective liftψ := fun y ↦ by
    obtain ⟨x, rfl⟩ := hψ_surj y
    exact ⟨QuotientGroup.mk x, rfl⟩
  refine ⟨liftψ.comp (bogomolovInvariantPresEquiv V πG hπG_surj).toMonoidHom,
    hliftψ_surj.comp (bogomolovInvariantPresEquiv V πG hπG_surj).surjective⟩

/-- If `V` defines a Schur–Baer variety, `G` is finite, and `A` is a marginal VP subgroup of `H`
with `H ⧸ A ≃* G`, then `Group.verbalSubgroup H V ⊓ A` is isomorphic to a subgroup of
`bogomolovInvariant V G`. -/
theorem exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf
    {V : Set (FreeGroup ℕ)} (hSB : IsSchurBaerVariety.{u} V)
    {G : Type u} {H : Type*} [Group G] [Finite G] [Group H]
    {A : Subgroup H} [A.Normal] (hA : IsMarginalVPSubgroup V A) (e : H ⧸ A ≃* G) :
    ∃ K : Subgroup (bogomolovInvariant V G),
      Nonempty (↥(Group.verbalSubgroup H V ⊓ A) ≃* K) := by
  have _ : Finite (bogomolovInvariant V G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  obtain ⟨φ, hφ⟩ := exists_surjective_hom_bogomolovInvariant_to_verbalSubgroup_inf hA e
  exact exists_subgroup_mulEquiv_of_surjective φ hφ

end MarginalVPQuotient

/-! ### 2. Subgroup, Sylow, Coprime-Order, and Exponent Theorems for Center-by-Center Varieties -/

section CenterByCenterSubgroupTheorems

/-- For any group extension `E : GroupExtension L GStar G` and subgroup `H ≤ G`, the preimage
`B := H.comap E.rightHom` contains `E.inl.range` and satisfies
`B ⧸ E.inl.range.subgroupOf B ≃* H`. -/
noncomputable def comapQuotientMulEquiv {L GStar G : Type*} [Group L] [Group GStar] [Group G]
    (E : GroupExtension L GStar G) (H : Subgroup G) :
    let B := H.comap E.rightHom
    B ⧸ E.inl.range.subgroupOf B ≃* H := by
  intro B
  let φ : B →* H := MonoidHom.codRestrict (E.rightHom.comp B.subtype) H (fun b ↦ b.2)
  have hφ_surj : Function.Surjective φ := fun ⟨h, hh⟩ ↦ by
    obtain ⟨g, hg⟩ := E.rightHom_surjective h
    exact ⟨⟨g, show E.rightHom g ∈ H by rwa [hg]⟩, Subtype.ext hg⟩
  have hφ_ker : φ.ker = E.inl.range.subgroupOf B := by
    ext b
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      Subtype.ext_iff]
    rfl
  exact (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)

/-- For any group extension `E : GroupExtension L GStar G` and `H : Subgroup G`,
`E.inl.range ≤ H.comap E.rightHom`. -/
theorem range_inl_le_comap {L GStar G : Type*} [Group L] [Group GStar] [Group G]
    (E : GroupExtension L GStar G) (H : Subgroup G) :
    E.inl.range ≤ H.comap E.rightHom := by
  rw [E.range_inl_eq_ker_rightHom]
  intro x hx
  change E.rightHom x ∈ H
  rw [MonoidHom.mem_ker.mp hx]
  exact H.one_mem

private theorem finite_and_index_eq_of_isVPCover {V : Set (FreeGroup ℕ)}
    (hSB : IsSchurBaerVariety.{u} V) {L GStar : Type*} {G : Type u} [Group L] [Group GStar]
    [Group G] [Finite G] {E : GroupExtension L GStar G} (hE : IsVPCover V E)
    {H : Subgroup G} {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    Finite GStar ∧ B.index = H.index := by
  have _ : Finite (bogomolovInvariant V G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  obtain ⟨_, ⟨eL⟩⟩ := isVPCover_iff.mp hE
  have hL_fin : Finite L := Finite.of_equiv _ eL.symm.toEquiv
  let eInl : L ≃* E.inl.range :=
    MulEquiv.ofBijective E.inl.rangeRestrict
      ⟨fun a b hab ↦ E.inl_injective (congr_arg Subtype.val hab), E.inl.rangeRestrict_surjective⟩
  have hR_fin : Finite E.inl.range := Finite.of_equiv _ eInl.toEquiv
  let eQuotG : GStar ⧸ E.inl.range ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq E.range_inl_eq_ker_rightHom).trans
      (QuotientGroup.quotientKerEquivOfSurjective E.rightHom E.rightHom_surjective)
  have hQ_fin : Finite (GStar ⧸ E.inl.range) := Finite.of_equiv _ eQuotG.symm.toEquiv
  have hR_fi : E.inl.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hGStar_fin : Finite GStar :=
    (Subgroup.finite_iff_finite_and_finiteIndex E.inl.range).mpr ⟨hR_fin, hR_fi⟩
  refine ⟨hGStar_fin, ?_⟩
  let eRB : E.inl.range.subgroupOf B ≃* E.inl.range :=
    (Subgroup.equivMapOfInjective (E.inl.range.subgroupOf B) B.subtype B.subtype_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hLB))
  have hcardGStar : Nat.card GStar = Nat.card E.inl.range * Nat.card G := by
    rw [← E.inl.range.card_mul_index, Subgroup.index_eq_card, Nat.card_congr eQuotG.toEquiv]
  have hcardB : Nat.card B = Nat.card E.inl.range * Nat.card H := by
    rw [← (E.inl.range.subgroupOf B).card_mul_index, Subgroup.index_eq_card,
      Nat.card_congr eRB.toEquiv, Nat.card_congr eBH.toEquiv]
  have hmul : (Nat.card E.inl.range * Nat.card H) * B.index =
      (Nat.card E.inl.range * Nat.card H) * H.index := by
    calc
      (Nat.card E.inl.range * Nat.card H) * B.index = Nat.card B * B.index := by rw [hcardB]
      _ = Nat.card GStar := B.card_mul_index
      _ = Nat.card E.inl.range * Nat.card G := hcardGStar
      _ = Nat.card E.inl.range * (Nat.card H * H.index) := by rw [H.card_mul_index]
      _ = (Nat.card E.inl.range * Nat.card H) * H.index := (mul_assoc _ _ _).symm
  have hpos : 0 < Nat.card E.inl.range * Nat.card H := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private theorem exists_subgroup_mulEquiv_of_le_of_mulEquiv {A B C : Type*} [Group A] [Group B]
    [Group C] {S₁ S₂ : Subgroup A} (hle : S₁ ≤ S₂) {K₀ : Subgroup B} (e : S₂ ≃* K₀)
    (eC : C ≃* S₁) :
    ∃ K : Subgroup B, Nonempty (C ≃* K) := by
  let ι : S₁ →* B := (K₀.subtype.comp e.toMonoidHom).comp (Subgroup.inclusion hle)
  have hι_inj : Function.Injective ι :=
    (K₀.subtype_injective.comp e.injective).comp (Subgroup.inclusion_injective hle)
  let eImg : S₁ ≃* ι.range :=
    MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b hab ↦ hι_inj (congr_arg (Subtype.val : ↥ι.range → B) hab),
        ι.rangeRestrict_surjective⟩
  exact ⟨ι.range, ⟨eC.trans eImg⟩⟩

private theorem isSchurBaerVariety_centerByCenterWord {r : ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordIn r w) :
    IsSchurBaerVariety.{u} {centerByCenterWord r w} := by
  obtain ⟨_, _, _, hT⟩ := hw.card_ge_two_centerByCenterWord
  exact hT.isSchurBaerVariety_singleton

/-- **Subgroup Theorem for Center-by-Center Varieties (Internal `B` Form)**: for an outer
commutator word `w` in `< r`, `V = {centerByCenterWord r w}`, a finite group `G` with a VP cover
`E : GroupExtension L GStar G`, a subgroup `H ≤ G`, and `B ≤ GStar` with `E.inl.range ≤ B` and
`B ⧸ E.inl.range.subgroupOf B ≃* H`, the commutator subgroup
`⁅Group.verbalSubgroup B {w}, subgroupPow (E.inl.range.subgroupOf B) H.index⁆` is isomorphic to
a subgroup of `bogomolovInvariant V H`. -/
theorem exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index_in_B
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    {H : Subgroup G} {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    ∃ K : Subgroup (bogomolovInvariant {centerByCenterWord r w} H),
      Nonempty (↥⁅Group.verbalSubgroup B {w},
        subgroupPow (E.inl.range.subgroupOf B) H.index⁆ ≃* K) := by
  have hSB : IsSchurBaerVariety.{u} {centerByCenterWord r w} :=
    isSchurBaerVariety_centerByCenterWord hw
  obtain ⟨hstem, _⟩ := isVPCover_iff.mp hE
  obtain ⟨hMVP, hVle⟩ := isVStemExtension_iff.mp hstem
  obtain ⟨hMarg, _⟩ := isMarginalVPExtension_iff.mp hMVP
  obtain ⟨hGStar_fin, hidx⟩ := finite_and_index_eq_of_isVPCover hSB hE hLB eBH
  have _ : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hL_le : E.inl.range ≤
      marginalSubgroup GStar {centerByCenterWord r w} ⊓
        Group.verbalSubgroup GStar {centerByCenterWord r w} :=
    le_inf (isMarginalExtension_iff.mp hMarg) hVle
  have hC_le_V : ⁅Group.verbalSubgroup B {w},
      subgroupPow (E.inl.range.subgroupOf B) H.index⁆ ≤
      Group.verbalSubgroup B {centerByCenterWord r w} := by
    rw [← hidx]
    exact commutator_verbalSubgroup_subgroupPow_subgroupOf_index_le B hw hL_le
  have hC_le_L : ⁅Group.verbalSubgroup B {w},
      subgroupPow (E.inl.range.subgroupOf B) H.index⁆ ≤
      E.inl.range.subgroupOf B :=
    (Subgroup.commutator_mono le_rfl (subgroupPow_le _ _)).trans
      (Subgroup.commutator_le_right _ _)
  have hMVP_B : IsMarginalVPSubgroup {centerByCenterWord r w} (E.inl.range.subgroupOf B) :=
    isMarginalVPSubgroup_subgroupOf B (isMarginalVPSubgroup_inl_range hMVP)
  obtain ⟨K₀, ⟨eK₀⟩⟩ :=
    exists_subgroup_bogomolovInvariant_mulEquiv_verbalSubgroup_inf hSB hMVP_B eBH
  exact exists_subgroup_mulEquiv_of_le_of_mulEquiv (le_inf hC_le_V hC_le_L) eK₀ (MulEquiv.refl _)

/-- **Subgroup Theorem for Center-by-Center Varieties**: for an outer commutator word `w` in `< r`,
`V = {centerByCenterWord r w}`, a finite group `G` with a VP cover `E : GroupExtension L GStar G`,
a subgroup `H ≤ G`, and `B ≤ GStar` with `E.inl.range ≤ B` and `B ⧸ E.inl.range.subgroupOf B ≃* H`,
the commutator subgroup `⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow E.inl.range
H.index⁆` is isomorphic to a subgroup of `bogomolovInvariant V H`. -/
theorem exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    {H : Subgroup G} {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    ∃ K : Subgroup (bogomolovInvariant {centerByCenterWord r w} H),
      Nonempty (↥⁅(Group.verbalSubgroup B {w}).map B.subtype,
        subgroupPow E.inl.range H.index⁆ ≃* K) := by
  obtain ⟨K, ⟨eK⟩⟩ :=
    exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index_in_B hw hE hLB eBH
  have hmap : ⁅Group.verbalSubgroup B {w},
      subgroupPow (E.inl.range.subgroupOf B) H.index⁆.map B.subtype =
      ⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow E.inl.range H.index⁆ := by
    rw [Subgroup.map_commutator, map_subgroupPow, Subgroup.map_subgroupOf_eq_of_le hLB]
  let eB : ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow E.inl.range H.index⁆ ≃*
      ↥⁅Group.verbalSubgroup B {w}, subgroupPow (E.inl.range.subgroupOf B) H.index⁆ :=
    ((Subgroup.equivMapOfInjective _ B.subtype B.subtype_injective).trans
      (MulEquiv.subgroupCongr hmap)).symm
  exact ⟨K, ⟨eB.trans eK⟩⟩

/-- **Sylow Subgroup Theorem for Center-by-Center Varieties**: under the assumptions of the
center-by-center subgroup theorem with `H = G_p : Sylow p G`, for any Sylow `p`-subgroup
`P : Sylow p L` of the VP-cover kernel `L`, the commutator subgroup
`⁅(Group.verbalSubgroup B {w}).map B.subtype, (P : Subgroup L).map E.inl⁆` is isomorphic to a
subgroup of `bogomolovInvariant {centerByCenterWord r w} G_p`. -/
theorem exists_subgroup_bogomolovInvariant_sylow_mulEquiv_commutator_sylow
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {p : ℕ} [hp : Fact p.Prime]
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    (Gp : Sylow p G) {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* Gp) (P : Sylow p L) :
    ∃ K : Subgroup (bogomolovInvariant {centerByCenterWord r w} Gp),
      Nonempty (↥⁅(Group.verbalSubgroup B {w}).map B.subtype,
        (P : Subgroup L).map E.inl⁆ ≃* K) := by
  obtain ⟨_, ⟨eL⟩⟩ := isVPCover_iff.mp hE
  have hSB : IsSchurBaerVariety.{u} {centerByCenterWord r w} :=
    isSchurBaerVariety_centerByCenterWord hw
  have _ : Finite (bogomolovInvariant {centerByCenterWord r w} G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  have _ : Finite L := Finite.of_equiv _ eL.symm.toEquiv
  have hcop : Nat.Coprime p (Gp : Subgroup G).index :=
    hp.out.coprime_iff_not_dvd.mpr Gp.not_dvd_index
  let P' : Sylow p (bogomolovInvariant {centerByCenterWord r w} G) :=
    P.mapSurjective (f := eL.toMonoidHom) eL.surjective
  have hP'_le : (P' : Subgroup (bogomolovInvariant {centerByCenterWord r w} G)) ≤
      powSubgroup (bogomolovInvariant {centerByCenterWord r w} G) (Gp : Subgroup G).index :=
    sylow_le_powSubgroup P' hcop
  let φ : bogomolovInvariant {centerByCenterWord r w} G →* GStar :=
    E.inl.comp eL.symm.toMonoidHom
  have hφ_range : φ.range = E.inl.range := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, φ]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eL.symm a, ha⟩, fun ⟨l, hl⟩ ↦ ⟨eL l, by simpa using hl⟩⟩
  have hPmap_eq : (P' : Subgroup (bogomolovInvariant {centerByCenterWord r w} G)).map φ =
      (P : Subgroup L).map E.inl := by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.comp_apply, φ]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha with ⟨l, hl, rfl⟩
      exact ⟨l, hl, by simp⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨eL l, ⟨l, hl, rfl⟩, by simp⟩
  have hP_le : (P : Subgroup L).map E.inl ≤ subgroupPow E.inl.range (Gp : Subgroup G).index := by
    rw [← hPmap_eq, ← hφ_range, ← map_powSubgroup_eq_subgroupPow_range]
    exact Subgroup.map_mono hP'_le
  obtain ⟨K₀, ⟨eK₀⟩⟩ :=
    exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index hw hE hLB eBH
  exact exists_subgroup_mulEquiv_of_le_of_mulEquiv
    (Subgroup.commutator_mono le_rfl hP_le) eK₀ (MulEquiv.refl _)

/-- **Coprime-Order Subgroup Theorem for Center-by-Center Varieties**: under the assumptions of the
center-by-center subgroup theorem, `⁅(Group.verbalSubgroup B {w}).map B.subtype,
subgroupCoprimeOrder E.inl.range H.index⁆` is isomorphic to a subgroup of
`bogomolovInvariant {centerByCenterWord r w} H`. -/
theorem exists_subgroup_bogomolovInvariant_mulEquiv_commutator_coprimeOrder
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    {H : Subgroup G} {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    ∃ K : Subgroup (bogomolovInvariant {centerByCenterWord r w} H),
      Nonempty (↥⁅(Group.verbalSubgroup B {w}).map B.subtype,
        subgroupCoprimeOrder E.inl.range H.index⁆ ≃* K) := by
  obtain ⟨_, ⟨eL⟩⟩ := isVPCover_iff.mp hE
  let φ : bogomolovInvariant {centerByCenterWord r w} G →* GStar :=
    E.inl.comp eL.symm.toMonoidHom
  have hφ_inj : Function.Injective φ := E.inl_injective.comp eL.symm.injective
  have hφ_range : φ.range = E.inl.range := by
    ext x
    simp only [MonoidHom.mem_range, MonoidHom.comp_apply, φ]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eL.symm a, ha⟩, fun ⟨l, hl⟩ ↦ ⟨eL l, by simpa using hl⟩⟩
  have hcop_le : subgroupCoprimeOrder E.inl.range H.index ≤ subgroupPow E.inl.range H.index := by
    rw [← hφ_range]
    exact (subgroupCoprimeOrder_le_subgroupPow_of_commGroup_hom φ hφ_inj H.index).2
  obtain ⟨K₀, ⟨eK₀⟩⟩ :=
    exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index hw hE hLB eBH
  exact exists_subgroup_mulEquiv_of_le_of_mulEquiv
    (Subgroup.commutator_mono le_rfl hcop_le) eK₀ (MulEquiv.refl _)

/-- **Exponent Bound for Center-by-Center Varieties**: under the assumptions of the
center-by-center subgroup theorem, both exponents are positive and
`Monoid.exponent ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆` divides
`H.index * Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H)`. -/
theorem exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    {H : Subgroup G} {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    0 < Monoid.exponent ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆ ∧
      0 < Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H) ∧
      Monoid.exponent ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆ ∣
        H.index * Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H) := by
  have hSB : IsSchurBaerVariety.{u} {centerByCenterWord r w} :=
    isSchurBaerVariety_centerByCenterWord hw
  obtain ⟨hstem, _⟩ := isVPCover_iff.mp hE
  obtain ⟨hMVP, _⟩ := isVStemExtension_iff.mp hstem
  obtain ⟨hMarg, _⟩ := isMarginalVPExtension_iff.mp hMVP
  obtain ⟨hGStar_fin, _⟩ := finite_and_index_eq_of_isVPCover hSB hE hLB eBH
  have _ : Finite (bogomolovInvariant {centerByCenterWord r w} H) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB H
  let C : Subgroup GStar := ⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆
  have hC_pos : 0 < Monoid.exponent C :=
    Nat.pos_of_ne_zero (Monoid.exponent_ne_zero.mpr Monoid.ExponentExists.of_finite)
  have hH_pos : 0 < Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H) :=
    Nat.pos_of_ne_zero (Monoid.exponent_ne_zero.mpr Monoid.ExponentExists.of_finite)
  refine ⟨hC_pos, hH_pos, ?_⟩
  have hTS : subgroupPow C H.index =
      ⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow E.inl.range H.index⁆ :=
    (commutator_map_verbalSubgroup_subgroupPow_eq hw B (isMarginalExtension_iff.mp hMarg)
      H.index).symm
  obtain ⟨K, ⟨eK⟩⟩ :=
    exists_subgroup_bogomolovInvariant_mulEquiv_commutator_pow_index hw hE hLB eBH
  have hPow_dvd : Monoid.exponent (subgroupPow C H.index) ∣
      Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H) := by
    let e' : subgroupPow C H.index ≃* K := (MulEquiv.subgroupCongr hTS).trans eK
    exact Monoid.exponent_dvd_of_monoidHom (K.subtype.comp e'.toMonoidHom)
      (K.subtype_injective.comp e'.injective)
  exact (exponent_dvd_mul_exponent_subgroupPow C H.index).trans (mul_dvd_mul_left H.index hPow_dvd)

/-- **Cyclic Subgroup Exponent Bound**: under the assumptions of the center-by-center subgroup
theorem, whenever `H` is cyclic,
`Monoid.exponent ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆ ∣ H.index`. -/
theorem exponent_commutator_dvd_index_of_isCyclic
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L GStar : Type*} {G : Type u} [Group L] [Group GStar] [Group G] [Finite G]
    {E : GroupExtension L GStar G} (hE : IsVPCover {centerByCenterWord r w} E)
    {H : Subgroup G} [IsCyclic H] {B : Subgroup GStar} (hLB : E.inl.range ≤ B)
    (eBH : B ⧸ E.inl.range.subgroupOf B ≃* H) :
    Monoid.exponent ↥⁅(Group.verbalSubgroup B {w}).map B.subtype, E.inl.range⁆ ∣ H.index := by
  have hcomm : ∀ x y : H, x * y = y * x := by
    let _ : CommGroup H := IsCyclic.commGroup
    exact mul_comm
  have hVbot : Group.verbalSubgroup H {centerByCenterWord r w} = ⊥ := by
    rw [Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet]
    intro v hv g
    rw [Set.mem_singleton_iff.mp hv, centerByCenterWord_def, evalWord_commElem, evalWord_commElem]
    exact commElem_eq_one_iff_mul_comm.mpr (hcomm _ _)
  have hsub : Subsingleton (bogomolovInvariant {centerByCenterWord r w} H) :=
    subsingleton_bogomolovInvariant_of_verbalSubgroup_eq_bot {centerByCenterWord r w} H hVbot
  have hexp1 : Monoid.exponent (bogomolovInvariant {centerByCenterWord r w} H) = 1 :=
    Nat.dvd_one.mp (Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ by
      rw [Subsingleton.elim x 1, one_pow])
  have hdvd :=
    (exponent_commutator_dvd_index_mul_exponent_bogomolovInvariant hw hE hLB eBH).2.2
  simpa [hexp1] using hdvd

end CenterByCenterSubgroupTheorems

/-! ### 3. Sylow Decomposition for Direct Products and Finite Nilpotent Groups -/

section SylowNilpotentTheorems

private theorem sylow_eq_top_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (P : Sylow p G) :
    (P : Subgroup G) = ⊤ := by
  have hdvd : P.toSubgroup.index ∣ Nat.card G := Subgroup.index_dvd_card P.toSubgroup
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
  rw [hm] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have hp_dvd : p ∣ P.toSubgroup.index := hk ▸ dvd_pow_self p hne
    exact P.not_dvd_index hp_dvd
  have hidx1 : P.toSubgroup.index = 1 := by simp [hk, hk0]
  exact Subgroup.index_eq_one.mp hidx1

private theorem sylow_mulEquiv_of_isPGroup {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) (P : Sylow p G) :
    Nonempty (P ≃* G) :=
  ⟨(MulEquiv.subgroupCongr (sylow_eq_top_of_isPGroup hG P)).trans Subgroup.topEquiv⟩

private theorem sylow_bogomolovInvariant_prod_coprime {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) {p : ℕ} [hp : Fact p.Prime]
    {H₁ : Type u} {H₂ : Type v} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (hH₁ : IsPGroup p H₁) (hH₂ : Nat.Coprime p (Nat.card H₂))
    (P : Sylow p (bogomolovInvariant V (H₁ × H₂))) :
    Nonempty (P ≃* bogomolovInvariant V H₁) := by
  have hSB_prod : IsSchurBaerVariety.{max u v} V :=
    isSchurBaerVariety_of_isOuterCommWordSet.{max u v} hV
  have hSB₁ : IsSchurBaerVariety.{u} V := isSchurBaerVariety_of_isOuterCommWordSet.{u} hV
  have hSB₂ : IsSchurBaerVariety.{v} V := isSchurBaerVariety_of_isOuterCommWordSet.{v} hV
  have _ : Finite (bogomolovInvariant V (H₁ × H₂)) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB_prod (H₁ × H₂)
  have _ : Finite (bogomolovInvariant V H₁) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB₁ H₁
  have _ : Finite (bogomolovInvariant V H₂) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB₂ H₂
  have hB₁_p : IsPGroup p (bogomolovInvariant V H₁) :=
    isPGroup_bogomolovInvariant_of_isPGroup hSB₁ hH₁
  obtain ⟨k, hk⟩ := bogomolovInvariant_card_dvd_of_isSchurBaerVariety hSB₂ H₂
  have hB₂_cop : Nat.Coprime p (Nat.card (bogomolovInvariant V H₂)) :=
    Nat.Coprime.coprime_dvd_right hk (hH₂.pow_right k)
  let eProd := bogomolovInvariantProdEquiv hV H₁ H₂
  let P' : Sylow p (bogomolovInvariant V H₁ × bogomolovInvariant V H₂) :=
    P.mapSurjective (f := eProd.toMonoidHom) eProd.surjective
  have eMap : P ≃* P' := P.equivMapOfInjective eProd.toMonoidHom eProd.injective
  obtain ⟨eLeft⟩ := sylow_prod_mulEquiv_left_of_coprime_card hB₁_p hB₂_cop P'
  exact ⟨eMap.trans eLeft⟩

/-- **Sylow Decomposition for Direct Products of Prime-Power Groups**: for any set `V` of outer
commutator words and finite `p`- and `q`-groups `H₁` and `H₂` (for any primes `p`, `q`, whether
distinct or equal), every Sylow `p`-subgroup of `bogomolovInvariant V (H₁ × H₂)` is isomorphic to
`bogomolovInvariant V Gp` for any Sylow `p`-subgroup `Gp` of `H₁ × H₂`. -/
theorem sylow_bogomolovInvariant_prod_mulEquiv {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {H₁ : Type u} {H₂ : Type v} [Group H₁] [Group H₂] [Finite H₁] [Finite H₂]
    (hH₁ : IsPGroup p H₁) (hH₂ : IsPGroup q H₂)
    (P : Sylow p (bogomolovInvariant V (H₁ × H₂))) (Gp : Sylow p (H₁ × H₂)) :
    Nonempty (P ≃* bogomolovInvariant V Gp) := by
  have hSB : IsSchurBaerVariety.{max u v} V :=
    isSchurBaerVariety_of_isOuterCommWordSet.{max u v} hV
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨m₁, hm₁⟩ := IsPGroup.iff_card.mp hH₁
    obtain ⟨m₂, hm₂⟩ := IsPGroup.iff_card.mp hH₂
    have hProd_p : IsPGroup p (H₁ × H₂) :=
      IsPGroup.of_card (by rw [Nat.card_prod, hm₁, hm₂, ← pow_add])
    have _ : Finite (bogomolovInvariant V (H₁ × H₂)) :=
      bogomolovInvariant_finite_of_isSchurBaerVariety hSB (H₁ × H₂)
    have hB_p : IsPGroup p (bogomolovInvariant V (H₁ × H₂)) :=
      isPGroup_bogomolovInvariant_of_isPGroup hSB hProd_p
    obtain ⟨eP⟩ := sylow_mulEquiv_of_isPGroup hB_p P
    obtain ⟨eGp⟩ := sylow_mulEquiv_of_isPGroup hProd_p Gp
    exact ⟨eP.trans (bogomolovInvariantCongr V eGp.symm)⟩
  · obtain ⟨m₂, hm₂⟩ := IsPGroup.iff_card.mp hH₂
    have hcop : Nat.Coprime p (Nat.card H₂) :=
      hm₂ ▸ ((Nat.coprime_primes hp.out hq.out).mpr hpq).pow_right m₂
    obtain ⟨eP⟩ := sylow_bogomolovInvariant_prod_coprime hV hH₁ hcop P
    obtain ⟨eGp⟩ := sylow_prod_mulEquiv_left_of_coprime_card hH₁ hcop Gp
    exact ⟨eP.trans (bogomolovInvariantCongr V eGp.symm)⟩

private theorem exists_mulEquiv_sylow_prod_coprime {G : Type u} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} [hp : Fact p.Prime] (Gp : Sylow p G) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K),
      Nat.Coprime p (Nat.card K) ∧ Nonempty (G ≃* Gp × K) := by
  classical
  by_cases hpG : p ∣ Nat.card G
  · have hp_mem : p ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp.out, hpG, Nat.card_pos.ne'⟩
    let pIdx : (Nat.card G).primeFactors := ⟨p, hp_mem⟩
    let eAll : (∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow q G, (↑Q : Subgroup G)) ≃* G :=
      Sylow.directProductOfNormal (fun {q hq Q} ↦ inferInstance)
    let K : Type u :=
      ∀ q : {q : (Nat.card G).primeFactors // q ≠ pIdx}, ∀ Q : Sylow q.1 G, (↑Q : Subgroup G)
    have hK_fin : Finite K := inferInstance
    have hK_cop : Nat.Coprime p (Nat.card K) := by
      rw [Nat.card_pi]
      refine Nat.Coprime.prod_right fun q _ ↦ ?_
      have _ : Fintype (Sylow (q.1 : ℕ) G) := Fintype.ofFinite _
      rw [Nat.card_pi]
      refine Nat.Coprime.prod_right fun Q _ ↦ ?_
      have hq_prime : Nat.Prime (q.1 : ℕ) := Nat.prime_of_mem_primeFactors q.1.2
      have _ : Fact (Nat.Prime (q.1 : ℕ)) := ⟨hq_prime⟩
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
      have hne : p ≠ (q.1 : ℕ) := fun heq ↦ q.2 (Subtype.ext heq.symm)
      exact hm ▸ ((Nat.coprime_primes hp.out hq_prime).mpr hne).pow_right m
    have hSubP : ∀ Q₁ Q₂ : Sylow p G, Q₁ = Q₂ := fun Q₁ Q₂ ↦ by
      have _ : Q₁.Normal := inferInstance
      exact Sylow.ext (le_antisymm (Q₁.isPGroup.le_sylow_of_normal Q₂)
        (Q₂.isPGroup.le_sylow_of_normal Q₁))
    let invFun : Gp × K → ∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow q G, (↑Q : Subgroup G) :=
      fun ⟨x, y⟩ q Q ↦
        if hq : q = pIdx then
          by
            subst hq
            have hQ : Gp = Q := hSubP Gp Q
            subst hQ
            exact x
        else
          y ⟨q, hq⟩ Q
    let toFun : (∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow q G, (↑Q : Subgroup G)) →
        Gp × K :=
      fun f ↦ (f pIdx Gp, fun q Q ↦ f q.1 Q)
    have hinv_left : ∀ f, invFun (toFun f) = f := by
      intro f
      funext q Q
      dsimp only [invFun, toFun]
      split_ifs with hq
      · subst hq
        have hQ : Gp = Q := hSubP Gp Q
        subst hQ
        rfl
      · rfl
    have hinv_right : ∀ z : Gp × K, toFun (invFun z) = z := by
      rintro ⟨x, y⟩
      exact Prod.ext (by simp [toFun, invFun])
        (funext fun q ↦ funext fun Q ↦ by simp [toFun, invFun, q.2])
    let eSplit : (∀ q : (Nat.card G).primeFactors, ∀ Q : Sylow q G, (↑Q : Subgroup G)) ≃*
        Gp × K := {
      toFun := toFun
      invFun := invFun
      left_inv := hinv_left
      right_inv := hinv_right
      map_mul' := fun _ _ ↦ rfl }
    exact ⟨K, inferInstance, hK_fin, hK_cop, ⟨eAll.symm.trans eSplit⟩⟩
  · have hcop : Nat.Coprime p (Nat.card G) := hp.out.coprime_iff_not_dvd.mpr hpG
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Gp.isPGroup
    have hdvd : p ^ m ∣ Nat.card G := hm ▸ Subgroup.card_subgroup_dvd_card (Gp : Subgroup G)
    have hm0 : m = 0 := by
      by_contra hne
      exact hpG ((dvd_pow_self p hne).trans hdvd)
    have hGp_card : Nat.card Gp = 1 := by simp [hm, hm0]
    have hGp_sub : Subsingleton Gp := Finite.card_le_one_iff_subsingleton.mp hGp_card.le
    let eTriv : G ≃* Gp × G := {
      toFun := fun g ↦ (1, g)
      invFun := Prod.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, g⟩ ↦ Prod.ext (Subsingleton.elim 1 x) rfl
      map_mul' := fun _ _ ↦ by simp }
    exact ⟨G, inferInstance, inferInstance, hcop, ⟨eTriv⟩⟩

/-- **Sylow Decomposition for Finite Nilpotent Groups**: for any (possibly infinite) set `V` of
outer commutator words, any finite nilpotent group `G`, any prime `p`, any Sylow `p`-subgroup
`P : Sylow p (bogomolovInvariant V G)`, and any Sylow `p`-subgroup `Gp : Sylow p G`,
`P ≃* bogomolovInvariant V Gp`. -/
theorem sylow_bogomolovInvariant_mulEquiv_of_isNilpotent {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) {p : ℕ} [hp : Fact p.Prime]
    {G : Type u} [Group G] [Finite G] [Group.IsNilpotent G]
    (P : Sylow p (bogomolovInvariant V G)) (Gp : Sylow p G) :
    Nonempty (P ≃* bogomolovInvariant V Gp) := by
  have hSB : IsSchurBaerVariety.{u} V := isSchurBaerVariety_of_isOuterCommWordSet.{u} hV
  have _ : Finite (bogomolovInvariant V G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  obtain ⟨K, _, _, hK_cop, ⟨eG⟩⟩ := exists_mulEquiv_sylow_prod_coprime Gp
  let eB : bogomolovInvariant V G ≃* bogomolovInvariant V (Gp × K) :=
    bogomolovInvariantCongr V eG
  let P' : Sylow p (bogomolovInvariant V (Gp × K)) :=
    P.mapSurjective (f := eB.toMonoidHom) eB.surjective
  have eMap : P ≃* P' := P.equivMapOfInjective eB.toMonoidHom eB.injective
  obtain ⟨eLeft⟩ := sylow_bogomolovInvariant_prod_coprime hV Gp.isPGroup hK_cop P'
  exact ⟨eMap.trans eLeft⟩

/-- **Triviality Criterion for Finite Nilpotent Groups**: for any set `V` of outer commutator words
and any finite nilpotent group `G`, if every Sylow `p`-subgroup `Gp` of `G` has trivial
`bogomolovInvariant V Gp`, then `bogomolovInvariant V G` is trivial. -/
theorem subsingleton_bogomolovInvariant_of_forall_sylow {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) {G : Type u} [Group G] [Finite G] [Group.IsNilpotent G]
    (h : ∀ (p : ℕ) [Fact p.Prime] (Gp : Sylow p G), Subsingleton (bogomolovInvariant V Gp)) :
    Subsingleton (bogomolovInvariant V G) := by
  have hSB : IsSchurBaerVariety.{u} V := isSchurBaerVariety_of_isOuterCommWordSet.{u} hV
  have _ : Finite (bogomolovInvariant V G) :=
    bogomolovInvariant_finite_of_isSchurBaerVariety hSB G
  refine Finite.card_le_one_iff_subsingleton.mp ?_
  by_contra hgt
  have hne1 : Nat.card (bogomolovInvariant V G) ≠ 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
  have _ : Fact p.Prime := ⟨hp⟩
  let P : Sylow p (bogomolovInvariant V G) := Classical.arbitrary _
  let Gp : Sylow p G := Classical.arbitrary _
  obtain ⟨e⟩ := sylow_bogomolovInvariant_mulEquiv_of_isNilpotent hV P Gp
  have _ : Subsingleton (bogomolovInvariant V Gp) := h p Gp
  have hP_sub : Subsingleton P := e.toEquiv.subsingleton
  have hP_card : Nat.card P = 1 := Nat.card_unique
  have hmul : Nat.card P * P.toSubgroup.index = Nat.card (bogomolovInvariant V G) :=
    P.toSubgroup.card_mul_index
  rw [hP_card, one_mul] at hmul
  exact P.not_dvd_index (hmul ▸ hpdvd)

end SylowNilpotentTheorems

end Papers.arxiv_2303_05765
