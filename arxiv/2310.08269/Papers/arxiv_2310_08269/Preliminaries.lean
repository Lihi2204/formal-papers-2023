module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.FilterBasis

import TauCeti.Order.Chain

/-!
# Preliminaries on Chain Refinements, Semi-Modular Lattices, and Group Topologies

This module develops the foundational lattice-theoretic and topological-group machinery from
Section 1 of Dekui Peng, *"On The Lattice of Group Topologies"* (`arXiv:2310.08269`), covering
chain refinements and the Jordan–Hölder chain condition on upper modular lattices, the complete
lattice of group topologies ordered by open-set inclusion, Pontryagin's identity neighborhood-basis
principle, subspace and coset-quotient topologies, Merzon's lemma, local bases of joins and
central-open meets, and Lamper's modularity theorem for abelian groups.

## Main declarations

- `Order.RefinesChain`, `Order.IsNonRefinableChain`, `Order.IsNonRefinableChainBetween`,
  `Order.isNonRefinableChainBetween_iff_maximal_Icc`,
  `Order.isNonRefinableChainBetween_pair_iff_covBy`, `Order.isUpperModularLattice_iff_wcovBy_sup`,
  `Set.Icc.isUpperModularLattice`, `Order.HasJordanHolderChainCondition`,
  `Order.hasJordanHolderChainCondition_of_isUpperModularLattice`.
- `GroupTopologyLattice`, `AddGroupTopologyLattice`, `GroupTopology.mulAddLatticeOrderIso`,
  `GroupTopologyLattice.IsPontryaginBasis`, `AddGroupTopologyLattice.IsPontryaginBasis`,
  `GroupTopologyLattice.ofPontryaginBasis`,
  `GroupTopologyLattice.exists_isOpen_and_hasBasis_nhds_one_iff`,
  `GroupTopologyLattice.ofPontryaginBasis_isHausdorff_iff`.
- `GroupTopologyLattice.comapHom`, `GroupTopologyLattice.restrict`,
  `GroupTopologyLattice.quotientCosetSpace`, `GroupTopologyLattice.isOpenMap_quotient_mk`,
  `GroupTopologyLattice.quotient`,
  `GroupTopologyLattice.eq_of_le_of_restrict_eq_of_quotientCosetSpace_eq`,
  `GroupTopologyLattice.hasBasis_sup`, `GroupTopologyLattice.hasBasis_inf_of_isOpen_center`,
  `GroupTopologyLattice.restrict_sup`, `GroupTopologyLattice.quotient_inf`,
  `GroupTopologyLattice.isModularLattice_of_commGroup`,
  `AddGroupTopologyLattice.isModularLattice_of_addCommGroup`.

## Source correspondence

In `lattice.tex` (Section 1):

- Open-set inclusion order on $\mathcal{L}_G$ (lines 114, 123–124) and modularity for abelian
  groups (line 128): `GroupTopologyLattice`, `AddGroupTopologyLattice`,
  `GroupTopologyLattice.le_iff_isOpen`, `GroupTopology.mulAddLatticeOrderIso`,
  `GroupTopologyLattice.isModularLattice_of_commGroup`,
  `AddGroupTopologyLattice.isModularLattice_of_addCommGroup`.
- Chain refinements, non-refinable chains, and covering pairs (lines 148, 208–216):
  `Order.RefinesChain`, `Order.IsNonRefinableChain`, `Order.IsNonRefinableChainBetween`,
  `Order.isNonRefinableChainBetween_iff_maximal_Icc`,
  `Order.isNonRefinableChainBetween_iff_isMaxChain_preimage`,
  `Order.isNonRefinableChainBetween_pair_iff_covBy`.
- Pontryagin's principle (`\label{Pont}`, lines 176–190):
  `GroupTopologyLattice.IsPontryaginBasis`, `AddGroupTopologyLattice.IsPontryaginBasis`,
  `GroupTopologyLattice.ofPontryaginBasis`,
  `GroupTopologyLattice.exists_isOpen_and_hasBasis_nhds_one_iff`,
  `GroupTopologyLattice.eq_of_hasBasis_nhds_one`,
  `GroupTopologyLattice.isHausdorff_iff_sInter_eq_singleton_of_hasBasis_nhds_one`.
- Subspace and coset quotient topologies and Merzon's lemma (`\label{Le2.1}`, lines 192–206):
  `GroupTopologyLattice.restrict`, `GroupTopologyLattice.quotientCosetSpace`,
  `GroupTopologyLattice.isOpenMap_quotient_mk`, `GroupTopologyLattice.quotient`,
  `GroupTopologyLattice.eq_of_le_of_restrict_eq_of_quotientCosetSpace_eq`.
- Local bases of joins and central-open meets (`\label{Fact}`, lines 222–228):
  `GroupTopologyLattice.hasBasis_sup`, `GroupTopologyLattice.hasBasis_inf_of_isOpen_center`.
- Subspace-join and quotient-meet identities (`\label{Prop:Oct11}`, lines 230–246):
  `GroupTopologyLattice.restrict_sup`, `GroupTopologyLattice.quotient_inf`.
- Semi-modular upper covering condition, closed intervals, and the Jordan–Hölder chain condition
  (`\label{JH}`, lines 253–264): `Order.isUpperModularLattice_iff_wcovBy_sup`,
  `Set.Icc.isUpperModularLattice`, `Order.HasJordanHolderChainCondition`,
  `Order.hasJordanHolderChainCondition_of_isUpperModularLattice`.
-/

@[expose] public section

namespace Papers.arxiv_2310_08269

open Filter Function Set Topology
open scoped Pointwise

namespace Set.Icc
lemma coe_covBy_coe {L : Type*} [Preorder L] {a b : L} {x y : Set.Icc a b} :
    (x : L) ⋖ (y : L) ↔ x ⋖ y :=
  ⟨fun h ↦ ⟨h.lt, fun _ hxz hzy ↦ h.2 hxz hzy⟩, fun h ↦ ⟨h.lt, fun z hxz hzy ↦
    h.2 (c := ⟨z, x.2.1.trans hxz.le, hzy.le.trans y.2.2⟩) hxz hzy⟩⟩
/-- Every closed interval `Set.Icc a b` in an upper modular lattice is upper modular. -/
theorem isUpperModularLattice {L : Type*} [Lattice L] [IsUpperModularLattice L] {a b : L} :
    IsUpperModularLattice (Set.Icc a b) where
  covBy_sup_of_inf_covBy h := coe_covBy_coe.mp (covBy_sup_of_inf_covBy_left (coe_covBy_coe.mpr h))
end Set.Icc

namespace Order
section Chains
variable {P : Type*} [PartialOrder P]
/-- A chain `C` in `P` *refines* a chain `D` if `D ⊆ C` and every element of `C` lies between two
elements of `D`. -/
def RefinesChain (C D : Set P) : Prop :=
  IsChain (· ≤ ·) C ∧ IsChain (· ≤ ·) D ∧ D ⊆ C ∧ ∀ c ∈ C, ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≤ c ∧ c ≤ d₂
lemma refinesChain_def (C D : Set P) : RefinesChain C D = (IsChain (· ≤ ·) C ∧ IsChain (· ≤ ·) D ∧
    D ⊆ C ∧ ∀ c ∈ C, ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≤ c ∧ c ≤ d₂) := rfl
@[simp, grind =] lemma refinesChain_iff {C D : Set P} : RefinesChain C D ↔ IsChain (· ≤ ·) C ∧
    IsChain (· ≤ ·) D ∧ D ⊆ C ∧ ∀ c ∈ C, ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≤ c ∧ c ≤ d₂ := Iff.rfl
/-- A chain `D` in `P` is *non-refinable* if every chain refining `D` equals `D`. -/
def IsNonRefinableChain (D : Set P) : Prop :=
  IsChain (· ≤ ·) D ∧ ∀ ⦃C : Set P⦄, RefinesChain C D → C = D
lemma isNonRefinableChain_def (D : Set P) :
    IsNonRefinableChain D = (IsChain (· ≤ ·) D ∧ ∀ ⦃C : Set P⦄, RefinesChain C D → C = D) := rfl
@[simp, grind =] lemma isNonRefinableChain_iff {D : Set P} :
    IsNonRefinableChain D ↔ IsChain (· ≤ ·) D ∧ ∀ ⦃C : Set P⦄, RefinesChain C D → C = D := Iff.rfl
/-- Single-element insertion characterization of `Order.IsNonRefinableChain`. -/
theorem isNonRefinableChain_iff_insert {D : Set P} :
    IsNonRefinableChain D ↔ IsChain (· ≤ ·) D ∧ ∀ c : P, (∃ d₁ ∈ D, d₁ ≤ c) →
      (∃ d₂ ∈ D, c ≤ d₂) → IsChain (· ≤ ·) (insert c D) → c ∈ D := by
  refine ⟨fun ⟨hD, hmax⟩ ↦ ⟨hD, fun c ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ hins ↦ ?_⟩,
    fun ⟨hD, hins⟩ ↦ ⟨hD, fun C ⟨hC, _, hDC, hbd⟩ ↦ Subset.antisymm (fun c hc ↦ ?_) hDC⟩⟩
  · have href : RefinesChain (insert c D) D := ⟨hins, hD, subset_insert c D, fun x hx ↦
      (eq_or_mem_of_mem_insert hx).elim (fun hxc ↦ hxc ▸ ⟨d₁, hd₁, d₂, hd₂, h₁, h₂⟩)
        (fun hxD ↦ ⟨x, hxD, x, hxD, le_rfl, le_rfl⟩)⟩
    exact hmax href ▸ mem_insert c D
  · obtain ⟨d₁, hd₁, d₂, hd₂, h₁, h₂⟩ := hbd c hc
    exact hins c ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ (hC.mono (insert_subset hc hDC))
/-- A set `C` is a *non-refinable chain between `a` and `b`* if `C` contains `a` and `b`, lies
inside `Set.Icc a b`, and is non-refinable. -/
def IsNonRefinableChainBetween (a b : P) (C : Set P) : Prop :=
  a ∈ C ∧ b ∈ C ∧ C ⊆ Set.Icc a b ∧ IsNonRefinableChain C
lemma isNonRefinableChainBetween_def (a b : P) (C : Set P) : IsNonRefinableChainBetween a b C =
    (a ∈ C ∧ b ∈ C ∧ C ⊆ Set.Icc a b ∧ IsNonRefinableChain C) := rfl
@[simp, grind =] lemma isNonRefinableChainBetween_iff {a b : P} {C : Set P} :
    IsNonRefinableChainBetween a b C ↔ a ∈ C ∧ b ∈ C ∧ C ⊆ Set.Icc a b ∧ IsNonRefinableChain C :=
  Iff.rfl
lemma IsNonRefinableChainBetween.le {a b : P} {C : Set P} (h : IsNonRefinableChainBetween a b C) :
    a ≤ b := (h.2.2.1 h.1).2
lemma IsNonRefinableChainBetween.isChain {a b : P} {C : Set P}
    (h : IsNonRefinableChainBetween a b C) : IsChain (· ≤ ·) C := h.2.2.2.1
/-- For `a ≤ b`, non-refinable chains between `a` and `b` coincide with maximal chains in
`Set.Icc a b`. -/
theorem isNonRefinableChainBetween_iff_maximal_Icc {a b : P} (hab : a ≤ b) {C : Set P} :
    IsNonRefinableChainBetween a b C ↔ IsChain (· ≤ ·) C ∧ C ⊆ Set.Icc a b ∧
      ∀ D : Set P, IsChain (· ≤ ·) D → D ⊆ Set.Icc a b → C ⊆ D → D = C := by
  refine ⟨fun ⟨ha, hb, hsub, hC, hnr⟩ ↦ ⟨hC, hsub, fun D hD hDIcc hCD ↦
    hnr ⟨hD, hC, hCD, fun d hd ↦ ⟨a, ha, b, hb, (hDIcc hd).1, (hDIcc hd).2⟩⟩⟩,
    fun ⟨hC, hsub, hmax⟩ ↦ ?_⟩
  have ha : a ∈ C := hmax (insert a C) (hC.insert fun x hx _ ↦ Or.inl (hsub hx).1)
    (insert_subset ⟨le_rfl, hab⟩ hsub) (subset_insert a C) ▸ mem_insert a C
  have hb : b ∈ C := hmax (insert b C) (hC.insert fun x hx _ ↦ Or.inr (hsub hx).2)
    (insert_subset ⟨hab, le_rfl⟩ hsub) (subset_insert b C) ▸ mem_insert b C
  refine ⟨ha, hb, hsub, hC, fun D ⟨hD, _, hCD, hbd⟩ ↦ hmax D hD (fun d hd ↦ ?_) hCD⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, h₁, h₂⟩ := hbd d hd
  exact ⟨(hsub hc₁).1.trans h₁, h₂.trans (hsub hc₂).2⟩

/-- For `a ≤ b`, `C` is a non-refinable chain between `a` and `b` iff `C ⊆ Set.Icc a b` and its
preimage in `Set.Icc a b` satisfies `IsMaxChain`. -/
theorem isNonRefinableChainBetween_iff_isMaxChain_preimage {a b : P} (hab : a ≤ b) {C : Set P} :
    IsNonRefinableChainBetween a b C ↔
      C ⊆ Set.Icc a b ∧ IsMaxChain (· ≤ ·) ((Subtype.val : Set.Icc a b → P) ⁻¹' C) := by
  rw [isNonRefinableChainBetween_iff_maximal_Icc hab]
  refine ⟨fun ⟨hC, hsub, hmax⟩ ↦ ⟨hsub,
    hC.preimage _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h, fun T hT hCT ↦ ?_⟩,
    fun ⟨hsub, hS, hmax⟩ ↦ ⟨?_, hsub, fun D hD hDIcc hCD ↦ ?_⟩⟩
  · have heq := hmax (Subtype.val '' T) (hT.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h)
      (by rintro _ ⟨x, -, rfl⟩; exact x.2) (fun x hx ↦ ⟨⟨x, hsub hx⟩, hCT hx, rfl⟩)
    ext x; exact ⟨fun hx ↦ hCT hx, fun hx ↦ by
      have hx_img : (x : P) ∈ Subtype.val '' T := ⟨x, hx, rfl⟩; rwa [heq] at hx_img⟩
  · rw [← Subtype.coe_image_of_subset hsub]
    exact hS.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h
  · have hpre_eq := hmax (hD.preimage _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h)
      (preimage_mono hCD)
    exact (Subtype.coe_image_of_subset hDIcc).symm.trans
      ((congrArg (Subtype.val '' ·) hpre_eq.symm).trans (Subtype.coe_image_of_subset hsub))

theorem isMaxChain_Icc_iff_isNonRefinableChainBetween_image {a b : P} (hab : a ≤ b)
    {S : Set (Set.Icc a b)} :
    IsMaxChain (· ≤ ·) S ↔ IsNonRefinableChainBetween a b (Subtype.val '' S) := by
  rw [isNonRefinableChainBetween_iff_isMaxChain_preimage hab,
    preimage_image_eq S Subtype.val_injective]
  exact ⟨fun h ↦ ⟨by rintro _ ⟨x, -, rfl⟩; exact x.2, h⟩, And.right⟩
theorem exists_isNonRefinableChainBetween_superset {a b : P} (hab : a ≤ b) {C₀ : Set P}
    (hC₀ : IsChain (· ≤ ·) C₀) (hsub : C₀ ⊆ Set.Icc a b) :
    ∃ M : Set P, C₀ ⊆ M ∧ IsNonRefinableChainBetween a b M := by
  obtain ⟨S, hS, hS_sub⟩ := (hC₀.preimage _ _ (Subtype.val : Set.Icc a b → P)
    Subtype.val_injective fun _ _ h ↦ h).exists_maxChain
  exact ⟨Subtype.val '' S, fun x hx ↦ ⟨⟨x, hsub hx⟩, hS_sub hx, rfl⟩,
    (isMaxChain_Icc_iff_isNonRefinableChainBetween_image hab).mp hS⟩
theorem exists_isNonRefinableChainBetween {a b : P} (hab : a ≤ b) :
    ∃ M : Set P, IsNonRefinableChainBetween a b M :=
  let ⟨M, _, hM⟩ := exists_isNonRefinableChainBetween_superset hab IsChain.empty (empty_subset _)
  ⟨M, hM⟩
theorem isNonRefinableChainBetween_self_iff {a : P} {C : Set P} :
    IsNonRefinableChainBetween a a C ↔ C = {a} := by
  rw [isNonRefinableChainBetween_iff_maximal_Icc le_rfl, Set.Icc_self]
  refine ⟨fun ⟨_, hsub, hmax⟩ ↦ (hmax {a} IsChain.singleton Subset.rfl hsub).symm, ?_⟩
  rintro rfl; exact ⟨IsChain.singleton, Subset.rfl, fun D _ hD hsub ↦ Subset.antisymm hD hsub⟩

/-- For `a < b`, `{a, b}` is a non-refinable chain between `a` and `b` iff `a ⋖ b`. -/
theorem isNonRefinableChainBetween_pair_iff_covBy {a b : P} (hab : a < b) :
    IsNonRefinableChainBetween a b {a, b} ↔ a ⋖ b := by
  rw [isNonRefinableChainBetween_iff_maximal_Icc hab.le]
  refine ⟨fun ⟨_, _, hmax⟩ ↦ ⟨hab, fun c hac hcb ↦ ?_⟩, fun hcov ↦ ?_⟩
  · have hchain : IsChain (· ≤ ·) (insert c {a, b}) :=
      (IsChain.pair hab.le).insert fun x hx _ ↦ (mem_insert_iff.mp hx).elim
        (fun hxa ↦ Or.inr (hxa ▸ hac.le)) (fun hxb ↦ Or.inl (mem_singleton_iff.mp hxb ▸ hcb.le))
    have hc_mem : c ∈ ({a, b} : Set P) := hmax (insert c {a, b}) hchain
      (insert_subset ⟨hac.le, hcb.le⟩ (insert_subset ⟨le_rfl, hab.le⟩
        (singleton_subset_iff.mpr ⟨hab.le, le_rfl⟩))) (subset_insert c {a, b}) ▸ mem_insert c {a, b}
    exact (mem_insert_iff.mp hc_mem).elim hac.ne' fun hcb' ↦ hcb.ne (mem_singleton_iff.mp hcb')
  · refine ⟨IsChain.pair hab.le, insert_subset ⟨le_rfl, hab.le⟩
      (singleton_subset_iff.mpr ⟨hab.le, le_rfl⟩), fun D _ hDIcc hsub ↦ ?_⟩
    rw [hcov.wcovBy.Icc_eq] at hDIcc; exact Subset.antisymm hDIcc hsub

private lemma peel_least_of_isNonRefinableChainBetween {a b : P} (hab : a < b) {C : Set P}
    (hC : IsNonRefinableChainBetween a b C) (hfin : C.Finite) :
    ∃ c₁ ∈ C \ {a}, a ⋖ c₁ ∧ c₁ ≤ b ∧ IsNonRefinableChainBetween c₁ b (C \ {a}) ∧
      (C \ {a}).Finite ∧ (C \ {a}).ncard + 1 = C.ncard := by
  obtain ⟨ha, hb, hsub, hnr⟩ := hC
  have hchain : IsChain (· ≤ ·) (C \ {a}) := hnr.1.diff
  obtain ⟨c₁, ⟨hc₁C, hc₁_ne⟩, hc₁_least⟩ := hchain.exists_isLeast hfin.sdiff ⟨b, hb, hab.ne'⟩
  have hac₁ : a < c₁ := lt_of_le_of_ne (hsub hc₁C).1 (Ne.symm hc₁_ne)
  have hc₁b : c₁ ≤ b := hc₁_least ⟨hb, hab.ne'⟩
  have hmaxC := (isNonRefinableChainBetween_iff_maximal_Icc hab.le).mp ⟨ha, hb, hsub, hnr⟩ |>.2.2
  have hcov : a ⋖ c₁ := ⟨hac₁, fun x hax hxc₁ ↦ by
    have hins : IsChain (· ≤ ·) (insert x C) := hnr.1.insert fun y hy _ ↦ by
      by_cases hya : y = a <;>
        [exact Or.inr (hya ▸ hax.le); exact Or.inl (hxc₁.le.trans (hc₁_least ⟨hy, hya⟩))]
    have heq := hmaxC (insert x C) hins
      (insert_subset ⟨hax.le, hxc₁.le.trans hc₁b⟩ hsub) (subset_insert x C)
    exact (hc₁_least ⟨heq ▸ mem_insert x C, hax.ne'⟩).not_gt hxc₁⟩
  refine ⟨c₁, ⟨hc₁C, hc₁_ne⟩, hcov, hc₁b, (isNonRefinableChainBetween_iff_maximal_Icc hc₁b).mpr
    ⟨hnr.1.diff, fun y hy ↦ ⟨hc₁_least hy, (hsub hy.1).2⟩, fun D hD hDIcc hCD ↦ ?_⟩,
    hfin.sdiff, ncard_sdiff_singleton_add_one ha hfin⟩
  have hC_sub : C ⊆ insert a D := fun y hy ↦ by
    by_cases hya : y = a <;> [exact hya ▸ mem_insert a D; exact mem_insert_of_mem a (hCD ⟨hy, hya⟩)]
  have heq := hmaxC (insert a D) (hD.insert fun d hd _ ↦ Or.inl (hac₁.le.trans (hDIcc hd).1))
    (insert_subset ⟨le_rfl, hab.le⟩ fun d hd ↦ ⟨hac₁.le.trans (hDIcc hd).1, (hDIcc hd).2⟩) hC_sub
  exact (insert_sdiff_self_of_notMem fun haD ↦ hac₁.not_ge (hDIcc haD).1).symm.trans
    (congrArg (· \ {a}) heq)

private lemma insert_covBy_isNonRefinableChainBetween {u y b : P} (huy : u ⋖ y) {K : Set P}
    (hK : IsNonRefinableChainBetween y b K) :
    IsNonRefinableChainBetween u b (insert u K) ∧ u ∉ K := by
  have hub : u ≤ b := huy.le.trans hK.le
  obtain ⟨hK_chain, hK_sub, hK_max⟩ := (isNonRefinableChainBetween_iff_maximal_Icc hK.le).mp hK
  refine ⟨(isNonRefinableChainBetween_iff_maximal_Icc hub).mpr
    ⟨hK_chain.insert fun k hk _ ↦ Or.inl (huy.le.trans (hK_sub hk).1),
      insert_subset ⟨le_rfl, hub⟩ fun k hk ↦ ⟨huy.le.trans (hK_sub hk).1, (hK_sub hk).2⟩,
      fun D hD hDIcc hsub ↦ Subset.antisymm (fun d hd ↦ ?_) hsub⟩,
    fun huK ↦ huy.lt.not_ge (hK.2.2.1 huK).1⟩
  rcases hD.total hd (hsub (mem_insert_of_mem u hK.1)) with hdy | hyd
  · exact (huy.wcovBy.eq_or_eq (hDIcc hd).1 hdy).elim (fun hdu ↦ hdu ▸ mem_insert u K)
      (fun hdy' ↦ hdy' ▸ mem_insert_of_mem u hK.1)
  · have heq : {z ∈ D | y ≤ z} = K := hK_max _ (hD.mono fun _ hz ↦ hz.1)
      (fun z hz ↦ ⟨hz.2, (hDIcc hz.1).2⟩)
      (fun k hk ↦ ⟨hsub (mem_insert_of_mem u hk), (hK_sub hk).1⟩)
    exact mem_insert_of_mem u (heq ▸ (⟨hd, hyd⟩ : d ∈ {z ∈ D | y ≤ z}))

end Chains

section SemiModularJordanHolder

/-- Upper covering characterization of upper modular lattices: `IsUpperModularLattice` holds iff
`b ⋖ a` implies `(b ⊔ c) ⩿ (a ⊔ c)` for all `c`. -/
theorem isUpperModularLattice_iff_wcovBy_sup (L : Type*) [Lattice L] :
    IsUpperModularLattice L ↔ ∀ ⦃a b : L⦄ (c : L), b ⋖ a → (b ⊔ c) ⩿ (a ⊔ c) := by
  refine ⟨fun h a b c hba ↦ ?_, fun h ↦ ⟨fun {x y} hcov ↦ ?_⟩⟩
  · rcases hba.eq_or_eq (le_inf hba.le le_sup_left) (inf_le_left : a ⊓ (b ⊔ c) ≤ a) with heq | heq
    · have hcov : b ⊔ c ⋖ a ⊔ (b ⊔ c) := covBy_sup_of_inf_covBy_left (by rwa [heq])
      rw [← sup_assoc, sup_eq_left.mpr hba.le] at hcov; exact hcov.wcovBy
    · exact (le_antisymm (sup_le_sup_right hba.le c)
        (sup_le (inf_eq_left.mp heq) le_sup_right)).wcovBy
  · have hw : (x ⊓ y) ⊔ y ⩿ x ⊔ y := h y hcov
    rw [sup_eq_right.mpr inf_le_right] at hw
    exact hw.covBy_of_lt (lt_of_le_of_ne le_sup_right fun hy ↦
      hcov.ne (inf_eq_left.mpr (le_sup_left.trans hy.symm.le)))

/-- A lattice `L` satisfies the *Jordan–Hölder chain condition* if for every `a < b` in `L`, either
all non-refinable chains between `a` and `b` are infinite, or all are finite of equal cardinality
`n + 1`. -/
def HasJordanHolderChainCondition (L : Type*) [Lattice L] : Prop :=
  ∀ ⦃a b : L⦄, a < b → (∀ C : Set L, IsNonRefinableChainBetween a b C → C.Infinite) ∨
    ∃ n : ℕ, ∀ C : Set L, IsNonRefinableChainBetween a b C → C.Finite ∧ C.ncard = n + 1
lemma hasJordanHolderChainCondition_def (L : Type*) [Lattice L] :
    HasJordanHolderChainCondition L = (∀ ⦃a b : L⦄, a < b →
      (∀ C : Set L, IsNonRefinableChainBetween a b C → C.Infinite) ∨
        ∃ n : ℕ, ∀ C : Set L, IsNonRefinableChainBetween a b C → C.Finite ∧ C.ncard = n + 1) := rfl
@[simp, grind =] lemma hasJordanHolderChainCondition_iff {L : Type*} [Lattice L] :
    HasJordanHolderChainCondition L ↔ ∀ ⦃a b : L⦄, a < b →
      (∀ C : Set L, IsNonRefinableChainBetween a b C → C.Infinite) ∨
        ∃ n : ℕ, ∀ C : Set L, IsNonRefinableChainBetween a b C → C.Finite ∧ C.ncard = n + 1 :=
  Iff.rfl

/-- Under `Order.HasJordanHolderChainCondition`, if one non-refinable chain between `a` and `b` is
finite, then every non-refinable chain between `a` and `b` is finite of the same cardinality. -/
theorem HasJordanHolderChainCondition.finite_and_ncard_eq_of_finite {L : Type*} [Lattice L]
    (hJH : HasJordanHolderChainCondition L) {a b : L} {C₁ C₂ : Set L}
    (hC₁ : IsNonRefinableChainBetween a b C₁) (hC₂ : IsNonRefinableChainBetween a b C₂)
    (hfin : C₁.Finite) : C₂.Finite ∧ C₁.ncard = C₂.ncard := by
  rcases hC₁.le.eq_or_lt with rfl | hab
  · rw [isNonRefinableChainBetween_self_iff.mp hC₁, isNonRefinableChainBetween_self_iff.mp hC₂]
    exact ⟨finite_singleton a, rfl⟩
  · exact (hJH hab).elim (fun hinf ↦ (hinf C₁ hC₁ hfin).elim) fun ⟨_, hn⟩ ↦
      ⟨(hn C₂ hC₂).1, (hn C₁ hC₁).2.trans (hn C₂ hC₂).2.symm⟩

private lemma finite_and_ncard_eq_of_isUpperModularLattice_aux {L : Type*} [Lattice L]
    [IsUpperModularLattice L] : ∀ (k : ℕ) {a b : L} {C₀ : Set L},
      IsNonRefinableChainBetween a b C₀ → C₀.Finite → C₀.ncard = k + 1 →
        ∀ {M : Set L}, IsNonRefinableChainBetween a b M → M.Finite ∧ M.ncard = k + 1
  | 0, a, b, C₀, hC₀, hfin₀, hcard₀, M, hM => by
    have hab : a = b := by
      by_contra hne; have h2 : ({a, b} : Set L).ncard = 2 := ncard_pair hne
      have hle := ncard_le_ncard (insert_subset hC₀.1 (singleton_subset_iff.mpr hC₀.2.1)) hfin₀
      omega
    subst hab; rw [isNonRefinableChainBetween_self_iff.mp hM]
    exact ⟨finite_singleton a, ncard_singleton a⟩
  | k + 1, a, b, C₀, hC₀, hfin₀, hcard₀, M, hM => by
    have hab : a < b := lt_of_le_of_ne hC₀.le fun heq ↦ by
      subst heq; rw [isNonRefinableChainBetween_self_iff.mp hC₀, ncard_singleton] at hcard₀; omega
    obtain ⟨c₁, -, hac₁, hc₁b, hC₀', hfin₀', hcard_step⟩ :=
      peel_least_of_isNonRefinableChainBetween hab hC₀ hfin₀
    have ih_c₁ : ∀ {N : Set L}, IsNonRefinableChainBetween c₁ b N →
        N.Finite ∧ N.ncard = k + 1 := fun hN ↦
      finite_and_ncard_eq_of_isUpperModularLattice_aux k hC₀' hfin₀' (by omega) hN
    have hIcc_fin : ∀ {D : Set L}, IsChain (· ≤ ·) D → D ⊆ Set.Icc c₁ b → D.Finite := fun hD hSub ↦
      let ⟨N, hDN, hN⟩ := exists_isNonRefinableChainBetween_superset hc₁b hD hSub
      (ih_c₁ hN).1.subset hDN
    have hwcov := (isUpperModularLattice_iff_wcovBy_sup L).mp inferInstance
    have hM_fin : M.Finite := by
      let M₁ : Set L := {m ∈ M | c₁ ≤ m}; let M₂ : Set L := {m ∈ M | ¬ c₁ ≤ m}
      have hM_eq : M = M₁ ∪ M₂ := by
        ext m; refine ⟨fun hm ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases h : c₁ ≤ m <;> [exact Or.inl ⟨hm, h⟩; exact Or.inr ⟨hm, h⟩]
      have hM₁_fin : M₁.Finite :=
        hIcc_fin (hM.isChain.mono fun _ hm ↦ hm.1) fun m hm ↦ ⟨hm.2, (hM.2.2.1 hm.1).2⟩
      let f : L → L := fun m ↦ c₁ ⊔ m
      have hf_fin : (f '' M₂).Finite := hIcc_fin
        ((Monotone.isChain_image fun _ _ hxy ↦ sup_le_sup_left hxy c₁)
          (hM.isChain.mono fun _ hm ↦ hm.1))
        (by rintro _ ⟨m, hm, rfl⟩; exact ⟨le_sup_left, sup_le hc₁b (hM.2.2.1 hm.1).2⟩)
      have hcov_M₂ : ∀ m ∈ M₂, m ⋖ c₁ ⊔ m := fun m hm ↦ by
        have hw : a ⊔ m ⩿ c₁ ⊔ m := hwcov m hac₁; rw [sup_eq_right.mpr (hM.2.2.1 hm.1).1] at hw
        exact hw.covBy_of_lt (lt_of_le_of_ne le_sup_right fun heq ↦
          hm.2 (le_sup_left.trans heq.symm.le))
      have hlt_absurd : ∀ {x y : L}, x ∈ M₂ → y ∈ M₂ → x < y → c₁ ⊔ x = c₁ ⊔ y → False :=
        fun {x y} hx hy hxy hfeq ↦ (hcov_M₂ x hx).2 hxy (by rw [hfeq]; exact (hcov_M₂ y hy).lt)
      have hf_inj : InjOn f M₂ := fun x hx y hy hfeq ↦ by
        by_contra hne
        exact (hM.isChain hx.1 hy.1 hne).elim (fun hxy ↦ hlt_absurd hx hy (lt_of_le_of_ne hxy hne)
          hfeq) (fun hyx ↦ hlt_absurd hy hx (lt_of_le_of_ne hyx (Ne.symm hne)) hfeq.symm)
      exact hM_eq ▸ hM₁_fin.union (Finite.of_finite_image hf_fin hf_inj)
    obtain ⟨m₁, -, ham₁, hm₁b, hM', -, hM_card_step⟩ :=
      peel_least_of_isNonRefinableChainBetween hab hM hM_fin
    refine ⟨hM_fin, ?_⟩
    by_cases hmc : m₁ = c₁
    · subst hmc; have h_eq := (ih_c₁ hM').2; omega
    · have hinf_eq : c₁ ⊓ m₁ = a :=
        (hac₁.wcovBy.eq_or_eq (le_inf hac₁.le ham₁.le) inf_le_left).resolve_right fun h ↦
          (ham₁.wcovBy.eq_or_eq hac₁.le (inf_eq_left.mp h)).elim hac₁.ne' fun h' ↦ hmc h'.symm
      have hcov_c₁ : c₁ ⋖ c₁ ⊔ m₁ := covBy_sup_of_inf_covBy_right (hinf_eq.symm ▸ ham₁)
      have hcov_m₁ : m₁ ⋖ c₁ ⊔ m₁ :=
        sup_comm m₁ c₁ ▸ covBy_sup_of_inf_covBy_right (by rw [inf_comm, hinf_eq]; exact hac₁)
      obtain ⟨K, hK⟩ := exists_isNonRefinableChainBetween (sup_le hc₁b hm₁b)
      obtain ⟨hins_c₁, hc₁_notMem⟩ := insert_covBy_isNonRefinableChainBetween hcov_c₁ hK
      obtain ⟨hins_c₁_fin, hins_c₁_card⟩ := ih_c₁ hins_c₁
      have hK_fin : K.Finite := hins_c₁_fin.subset (subset_insert c₁ K)
      have hK_card : K.ncard + 1 = k + 1 := by
        rwa [ncard_insert_of_notMem hc₁_notMem hK_fin] at hins_c₁_card
      obtain ⟨hins_m₁, hm₁_notMem⟩ := insert_covBy_isNonRefinableChainBetween hcov_m₁ hK
      have hM'_card := (finite_and_ncard_eq_of_isUpperModularLattice_aux k hins_m₁
        (hK_fin.insert m₁) ((ncard_insert_of_notMem hm₁_notMem hK_fin).trans hK_card) hM').2
      omega
/-- Every upper modular (semi-modular) lattice — finite or infinite — satisfies the Jordan–Hölder
chain condition (`Order.HasJordanHolderChainCondition`). -/
theorem hasJordanHolderChainCondition_of_isUpperModularLattice (L : Type*) [Lattice L]
    [IsUpperModularLattice L] : HasJordanHolderChainCondition L := by
  intro a b _
  by_cases h : ∃ C₀ : Set L, IsNonRefinableChainBetween a b C₀ ∧ C₀.Finite
  · obtain ⟨C₀, hC₀, hfin⟩ := h
    have hpos : 0 < C₀.ncard := (ncard_pos hfin).mpr ⟨a, hC₀.1⟩
    exact Or.inr ⟨C₀.ncard - 1, fun M hM ↦
      finite_and_ncard_eq_of_isUpperModularLattice_aux (C₀.ncard - 1) hC₀ hfin (by omega) hM⟩
  · push Not at h; exact Or.inl fun C hC hfin ↦ h C hC hfin
end SemiModularJordanHolder
end Order

/-- The complete lattice $\mathcal{L}_G$ of group topologies on `G`, ordered by open-set inclusion
($\bot$ indiscrete, $\top$ discrete). -/
abbrev GroupTopologyLattice (G : Type*) [Group G] : Type _ := (GroupTopology G)ᵒᵈ

/-- The complete lattice $\mathcal{L}_G$ of additive group topologies on `G`, ordered by open-set
inclusion ($\bot$ indiscrete, $\top$ discrete). -/
abbrev AddGroupTopologyLattice (G : Type*) [AddGroup G] : Type _ := (AddGroupTopology G)ᵒᵈ

attribute [to_additive existing] GroupTopologyLattice

namespace GroupTopologyLattice

section Basic

variable {G : Type*} [Group G]

/-- Underlying `TopologicalSpace G` of `τ : GroupTopologyLattice G`. -/
@[to_additive (attr := instance_reducible)
/-- Underlying `TopologicalSpace G` of `τ : AddGroupTopologyLattice G`. -/]
def toTopSpace (τ : GroupTopologyLattice G) : TopologicalSpace G :=
  (OrderDual.ofDual τ).toTopologicalSpace
@[to_additive] lemma toTopSpace_def (τ : GroupTopologyLattice G) :
    τ.toTopSpace = (OrderDual.ofDual τ).toTopologicalSpace := rfl
/-- Every `τ : GroupTopologyLattice G` equips `G` with a topological group structure. -/
@[to_additive /-- Every `τ : AddGroupTopologyLattice G` equips `G` with a topological additive
group structure. -/]
instance isTopologicalGroup_toTopSpace (τ : GroupTopologyLattice G) :
    @IsTopologicalGroup G τ.toTopSpace _ := (OrderDual.ofDual τ).toIsTopologicalGroup
/-- Construct an element of `GroupTopologyLattice G` from `t` and `@IsTopologicalGroup G t _`. -/
@[to_additive /-- Construct an element of `AddGroupTopologyLattice G` from `t` and
`@IsTopologicalAddGroup G t _`. -/]
def mk' (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _) : GroupTopologyLattice G :=
  OrderDual.toDual ⟨t, ht⟩
@[to_additive] lemma mk'_def (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _) :
    mk' t ht = OrderDual.toDual ⟨t, ht⟩ := rfl
@[to_additive (attr := simp, grind =)]
lemma mk'_toTopSpace (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _) :
    (mk' t ht).toTopSpace = t := rfl
@[to_additive] theorem toTopSpace_injective : Injective (toTopSpace (G := G)) :=
  GroupTopology.toTopologicalSpace_injective.comp OrderDual.ofDual.injective
@[to_additive (attr := simp, grind =)]
lemma toTopSpace_inj {σ τ : GroupTopologyLattice G} : σ.toTopSpace = τ.toTopSpace ↔ σ = τ :=
  toTopSpace_injective.eq_iff
/-- Predicate expressing that `U : Set G` is open with respect to `τ : GroupTopologyLattice G`. -/
@[to_additive /-- Predicate expressing that `U : Set G` is open with respect to
`τ : AddGroupTopologyLattice G`. -/]
def IsOpen (τ : GroupTopologyLattice G) (U : Set G) : Prop := @_root_.IsOpen G τ.toTopSpace U
@[to_additive] lemma isOpen_def (τ : GroupTopologyLattice G) (U : Set G) :
    τ.IsOpen U = @_root_.IsOpen G τ.toTopSpace U := rfl
/-- Neighborhood filter of `x : G` with respect to `τ : GroupTopologyLattice G`. -/
@[to_additive /-- Neighborhood filter of `x : G` in `τ : AddGroupTopologyLattice G`. -/]
def nhds (τ : GroupTopologyLattice G) (x : G) : Filter G := @_root_.nhds G τ.toTopSpace x
@[to_additive] lemma nhds_def (τ : GroupTopologyLattice G) (x : G) :
    τ.nhds x = @_root_.nhds G τ.toTopSpace x := rfl
/-- Predicate expressing that `(G, τ.toTopSpace)` is Hausdorff (`T2Space`). -/
@[to_additive /-- Predicate expressing that `(G, τ.toTopSpace)` is Hausdorff (`T2Space`). -/]
def IsHausdorff (τ : GroupTopologyLattice G) : Prop := @T2Space G τ.toTopSpace
@[to_additive] lemma isHausdorff_def (τ : GroupTopologyLattice G) :
    τ.IsHausdorff = @T2Space G τ.toTopSpace := rfl
@[to_additive] theorem le_iff_toTopSpace {τ σ : GroupTopologyLattice G} :
    τ ≤ σ ↔ σ.toTopSpace ≤ τ.toTopSpace := Iff.rfl
/-- Open-set inclusion characterization of the order on `GroupTopologyLattice G`: `τ ≤ σ` iff every
`τ`-open set is `σ`-open. -/
@[to_additive] theorem le_iff_isOpen {τ σ : GroupTopologyLattice G} :
    τ ≤ σ ↔ ∀ U : Set G, τ.IsOpen U → σ.IsOpen U := TopologicalSpace.le_def
@[to_additive] theorem ext_isOpen {τ σ : GroupTopologyLattice G}
    (h : ∀ U : Set G, τ.IsOpen U ↔ σ.IsOpen U) : τ = σ :=
  le_antisymm (le_iff_isOpen.mpr fun U hU ↦ (h U).mp hU)
    (le_iff_isOpen.mpr fun U hU ↦ (h U).mpr hU)
/-- Identity-neighborhood characterization of the order on `GroupTopologyLattice G`: `τ ≤ σ` iff
`σ.nhds 1 ≤ τ.nhds 1`. -/
@[to_additive] theorem le_iff_nhds_one {τ σ : GroupTopologyLattice G} :
    τ ≤ σ ↔ σ.nhds 1 ≤ τ.nhds 1 := by
  rw [le_iff_toTopSpace, le_iff_nhds]; refine ⟨fun h ↦ h 1, fun h x ↦ ?_⟩
  rw [nhds_def, nhds_def] at h
  rw [← @map_mul_left_nhds_one G σ.toTopSpace _ σ.isTopologicalGroup_toTopSpace x,
    ← @map_mul_left_nhds_one G τ.toTopSpace _ τ.isTopologicalGroup_toTopSpace x]
  exact Filter.map_mono h
@[to_additive] theorem eq_iff_nhds_one {τ σ : GroupTopologyLattice G} :
    τ = σ ↔ τ.nhds 1 = σ.nhds 1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ toTopSpace_injective <|
    IsTopologicalGroup.ext τ.isTopologicalGroup_toTopSpace σ.isTopologicalGroup_toTopSpace h⟩
/-- `⊥ : GroupTopologyLattice G` is the indiscrete topology (`⊤ : TopologicalSpace G`). -/
@[to_additive (attr := simp, grind =)]
theorem bot_toTopSpace : (⊥ : GroupTopologyLattice G).toTopSpace = ⊤ := rfl
/-- `⊤ : GroupTopologyLattice G` is the discrete topology (`⊥ : TopologicalSpace G`). -/
@[to_additive (attr := simp, grind =)]
theorem top_toTopSpace : (⊤ : GroupTopologyLattice G).toTopSpace = ⊥ := rfl
@[to_additive (attr := simp, grind =)]
theorem sup_toTopSpace (σ τ : GroupTopologyLattice G) :
    (σ ⊔ τ).toTopSpace = σ.toTopSpace ⊓ τ.toTopSpace := rfl
@[to_additive (attr := simp, grind =)]
theorem sup_nhds (σ τ : GroupTopologyLattice G) (x : G) :
    (σ ⊔ τ).nhds x = σ.nhds x ⊓ τ.nhds x := by
  rw [nhds_def, sup_toTopSpace, nhds_inf, ← nhds_def, ← nhds_def]
@[to_additive] private lemma exists_nhds_one_mul_subset (τ : GroupTopologyLattice G) {U : Set G}
    (hU : U ∈ τ.nhds 1) : ∃ V ∈ τ.nhds 1, V * V ⊆ U := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [nhds_def] at hU ⊢
  have hcont : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hU)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hcont
  obtain ⟨V, hV, hV_sub⟩ := hcont
  exact ⟨V, hV, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hV_sub (mk_mem_prod ha hb)⟩
end Basic
end GroupTopologyLattice

namespace GroupTopology

/-- Canonical order isomorphism between `GroupTopologyLattice (Multiplicative G)` and
`AddGroupTopologyLattice G` for any additive group `G`. -/
def mulAddLatticeOrderIso (G : Type*) [AddGroup G] :
    GroupTopologyLattice (Multiplicative G) ≃o AddGroupTopologyLattice G where
  toFun τ := AddGroupTopologyLattice.mk' (τ.toTopSpace.induced Multiplicative.ofAdd) (by
    let _ : TopologicalSpace (Multiplicative G) := τ.toTopSpace
    let _ : TopologicalSpace G := τ.toTopSpace.induced Multiplicative.ofAdd
    have hind : IsInducing (Multiplicative.ofAdd : G → Multiplicative G) := ⟨rfl⟩
    exact { toContinuousAdd := ⟨hind.continuous_iff.mpr
              (continuous_mul.comp (hind.continuous.prodMap hind.continuous))⟩
            toContinuousNeg := ⟨hind.continuous_iff.mpr (continuous_inv.comp hind.continuous)⟩ })
  invFun σ := GroupTopologyLattice.mk' (σ.toTopSpace.induced Multiplicative.toAdd) (by
    let _ : TopologicalSpace G := σ.toTopSpace
    let _ : TopologicalSpace (Multiplicative G) := σ.toTopSpace.induced Multiplicative.toAdd
    have hind : IsInducing (Multiplicative.toAdd : Multiplicative G → G) := ⟨rfl⟩
    exact { toContinuousMul := ⟨hind.continuous_iff.mpr
              (continuous_add.comp (hind.continuous.prodMap hind.continuous))⟩
            toContinuousInv := ⟨hind.continuous_iff.mpr (continuous_neg.comp hind.continuous)⟩ })
  left_inv τ := GroupTopologyLattice.toTopSpace_injective <| by
    change (τ.toTopSpace.induced Multiplicative.ofAdd).induced Multiplicative.toAdd = τ.toTopSpace
    rw [induced_compose]; exact @induced_id _ τ.toTopSpace
  right_inv σ := AddGroupTopologyLattice.toTopSpace_injective <| by
    change (σ.toTopSpace.induced Multiplicative.toAdd).induced Multiplicative.ofAdd = σ.toTopSpace
    rw [induced_compose]; exact @induced_id _ σ.toTopSpace
  map_rel_iff' {τ₁ τ₂} := by
    rw [AddGroupTopologyLattice.le_iff_toTopSpace, GroupTopologyLattice.le_iff_toTopSpace]
    refine ⟨fun h ↦ ?_, fun h ↦ induced_mono h⟩
    have h' : (τ₂.toTopSpace.induced Multiplicative.ofAdd).induced Multiplicative.toAdd ≤
        (τ₁.toTopSpace.induced Multiplicative.ofAdd).induced Multiplicative.toAdd := induced_mono h
    have hcomp : (Multiplicative.ofAdd : G → Multiplicative G) ∘ Multiplicative.toAdd = id := rfl
    rwa [induced_compose, induced_compose, hcomp, @induced_id _ τ₂.toTopSpace,
      @induced_id _ τ₁.toTopSpace] at h'

@[simp, grind =] lemma mulAddLatticeOrderIso_toTopSpace {G : Type*} [AddGroup G]
    (τ : GroupTopologyLattice (Multiplicative G)) :
    (mulAddLatticeOrderIso G τ).toTopSpace = τ.toTopSpace.induced Multiplicative.ofAdd := rfl
@[simp, grind =] lemma mulAddLatticeOrderIso_symm_toTopSpace {G : Type*} [AddGroup G]
    (σ : AddGroupTopologyLattice G) :
    ((mulAddLatticeOrderIso G).symm σ).toTopSpace = σ.toTopSpace.induced Multiplicative.toAdd := rfl
@[simp, grind =] lemma mulAddLatticeOrderIso_isOpen_iff {G : Type*} [AddGroup G]
    (τ : GroupTopologyLattice (Multiplicative G)) (U : Set G) :
    (mulAddLatticeOrderIso G τ).IsOpen U ↔ τ.IsOpen (Multiplicative.toAdd ⁻¹' U) := by
  rw [AddGroupTopologyLattice.isOpen_def, mulAddLatticeOrderIso_toTopSpace,
    @isOpen_induced_iff G (Multiplicative G) τ.toTopSpace U Multiplicative.ofAdd,
    GroupTopologyLattice.isOpen_def]
  refine ⟨fun ⟨V, hV, hVU⟩ ↦ ?_, fun hU ↦ ⟨Multiplicative.toAdd ⁻¹' U, hU, rfl⟩⟩
  have hV_eq : V = Multiplicative.toAdd ⁻¹' U := by
    ext x; simpa using congrArg (Multiplicative.toAdd x ∈ ·) hVU
  exact hV_eq ▸ hV
@[simp, grind =] lemma mulAddLatticeOrderIso_symm_isOpen_iff {G : Type*} [AddGroup G]
    (σ : AddGroupTopologyLattice G) (V : Set (Multiplicative G)) :
    ((mulAddLatticeOrderIso G).symm σ).IsOpen V ↔ σ.IsOpen (Multiplicative.ofAdd ⁻¹' V) := by
  rw [GroupTopologyLattice.isOpen_def, mulAddLatticeOrderIso_symm_toTopSpace,
    @isOpen_induced_iff (Multiplicative G) G σ.toTopSpace V Multiplicative.toAdd,
    AddGroupTopologyLattice.isOpen_def]
  refine ⟨fun ⟨U, hU, hUV⟩ ↦ ?_, fun hV ↦ ⟨Multiplicative.ofAdd ⁻¹' V, hV, rfl⟩⟩
  have hU_eq : U = Multiplicative.ofAdd ⁻¹' V := by
    ext x; simpa using congrArg (Multiplicative.ofAdd x ∈ ·) hUV
  exact hU_eq ▸ hU
@[simp, grind =] lemma mulAddLatticeOrderIso_isHausdorff_iff {G : Type*} [AddGroup G]
    (τ : GroupTopologyLattice (Multiplicative G)) :
    (mulAddLatticeOrderIso G τ).IsHausdorff ↔ τ.IsHausdorff := by
  rw [AddGroupTopologyLattice.isHausdorff_def, GroupTopologyLattice.isHausdorff_def,
    mulAddLatticeOrderIso_toTopSpace]
  let _ : TopologicalSpace (Multiplicative G) := τ.toTopSpace
  let _ : TopologicalSpace G := τ.toTopSpace.induced Multiplicative.ofAdd
  have hemb₁ : IsEmbedding (Multiplicative.ofAdd : G → Multiplicative G) :=
    ⟨⟨rfl⟩, Multiplicative.ofAdd.injective⟩
  have h_eq : τ.toTopSpace =
      (τ.toTopSpace.induced Multiplicative.ofAdd).induced Multiplicative.toAdd := by
    rw [induced_compose]; exact induced_id.symm
  have hemb₂ : IsEmbedding (Multiplicative.toAdd : Multiplicative G → G) :=
    ⟨⟨h_eq⟩, Multiplicative.toAdd.injective⟩
  exact ⟨fun _ ↦ hemb₂.t2Space, fun _ ↦ hemb₁.t2Space⟩
@[simp, grind =] lemma mulAddLatticeOrderIso_symm_isHausdorff_iff {G : Type*} [AddGroup G]
    (σ : AddGroupTopologyLattice G) :
    ((mulAddLatticeOrderIso G).symm σ).IsHausdorff ↔ σ.IsHausdorff := by
  rw [← mulAddLatticeOrderIso_isHausdorff_iff ((mulAddLatticeOrderIso G).symm σ),
    OrderIso.apply_symm_apply]

end GroupTopology

namespace GroupTopologyLattice

/-- Pontryagin's conditions for `ℬ` to form an open identity-neighborhood basis on `G`. -/
@[to_additive
/-- Pontryagin's conditions for `ℬ` to form an open zero-neighborhood basis. -/]
def IsPontryaginBasis {G : Type*} [Group G] (ℬ : Set (Set G)) : Prop :=
  ℬ.Nonempty ∧ (∀ U ∈ ℬ, (1 : G) ∈ U) ∧ (∀ U ∈ ℬ, ∃ V ∈ ℬ, V * V ⊆ U) ∧
    (∀ U ∈ ℬ, ∃ V ∈ ℬ, V⁻¹ ⊆ U) ∧ (∀ U ∈ ℬ, ∀ x ∈ U, ∃ V ∈ ℬ, (fun v ↦ x * v) '' V ⊆ U) ∧
    (∀ U ∈ ℬ, ∀ x : G, ∃ V ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' V ⊆ U) ∧
    (∀ U ∈ ℬ, ∀ V ∈ ℬ, ∃ W ∈ ℬ, W ⊆ U ∩ V)
@[to_additive]
lemma isPontryaginBasis_def {G : Type*} [Group G] (ℬ : Set (Set G)) :
    IsPontryaginBasis ℬ = (ℬ.Nonempty ∧ (∀ U ∈ ℬ, (1 : G) ∈ U) ∧
      (∀ U ∈ ℬ, ∃ V ∈ ℬ, V * V ⊆ U) ∧ (∀ U ∈ ℬ, ∃ V ∈ ℬ, V⁻¹ ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ x ∈ U, ∃ V ∈ ℬ, (fun v ↦ x * v) '' V ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ x : G, ∃ V ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' V ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ V ∈ ℬ, ∃ W ∈ ℬ, W ⊆ U ∩ V)) := rfl
@[to_additive (attr := simp, grind =)]
lemma isPontryaginBasis_iff {G : Type*} [Group G] {ℬ : Set (Set G)} :
    IsPontryaginBasis ℬ ↔ ℬ.Nonempty ∧ (∀ U ∈ ℬ, (1 : G) ∈ U) ∧
      (∀ U ∈ ℬ, ∃ V ∈ ℬ, V * V ⊆ U) ∧ (∀ U ∈ ℬ, ∃ V ∈ ℬ, V⁻¹ ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ x ∈ U, ∃ V ∈ ℬ, (fun v ↦ x * v) '' V ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ x : G, ∃ V ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' V ⊆ U) ∧
      (∀ U ∈ ℬ, ∀ V ∈ ℬ, ∃ W ∈ ℬ, W ⊆ U ∩ V) := Iff.rfl
/-- Convert `GroupTopologyLattice.IsPontryaginBasis` into a `GroupFilterBasis`. -/
@[to_additive (attr := instance_reducible)
/-- Convert `AddGroupTopologyLattice.IsPontryaginBasis` into an `AddGroupFilterBasis`. -/]
def IsPontryaginBasis.toGroupFilterBasis {G : Type*} [Group G] {ℬ : Set (Set G)}
    (hℬ : IsPontryaginBasis ℬ) : GroupFilterBasis G where
  sets := ℬ; nonempty := hℬ.1; one' {U} hU := hℬ.2.1 U hU; mul' {U} hU := hℬ.2.2.1 U hU
  inter_sets {U V} hU hV := hℬ.2.2.2.2.2.2 U hU V hV
  inv' {U} hU :=
    let ⟨V, hV, hVU⟩ := hℬ.2.2.2.1 U hU; ⟨V, hV, fun _ hx ↦ hVU (Set.inv_mem_inv.mpr hx)⟩
  conj' x₀ {U} hU := let ⟨V, hV, hVU⟩ := hℬ.2.2.2.2.2.1 U hU x₀; ⟨V, hV, image_subset_iff.mp hVU⟩

section Pontryagin
variable {G : Type*} [Group G]
/-- Construct the group topology determined by a Pontryagin basis `ℬ`. -/
@[to_additive /-- Construct the additive group topology determined by a Pontryagin basis `ℬ`. -/]
def ofPontryaginBasis (ℬ : Set (Set G)) (hℬ : IsPontryaginBasis ℬ) :
    GroupTopologyLattice G :=
  mk' hℬ.toGroupFilterBasis.topology hℬ.toGroupFilterBasis.isTopologicalGroup
@[to_additive] lemma ofPontryaginBasis_def (ℬ : Set (Set G))
    (hℬ : IsPontryaginBasis ℬ) : ofPontryaginBasis ℬ hℬ =
      mk' hℬ.toGroupFilterBasis.topology hℬ.toGroupFilterBasis.isTopologicalGroup := rfl
@[to_additive] theorem ofPontryaginBasis_hasBasis_nhds_one (ℬ : Set (Set G))
    (hℬ : IsPontryaginBasis ℬ) :
    ((ofPontryaginBasis ℬ hℬ).nhds 1).HasBasis (· ∈ ℬ) id :=
  hℬ.toGroupFilterBasis.nhds_one_hasBasis
@[to_additive] theorem ofPontryaginBasis_isOpen (ℬ : Set (Set G))
    (hℬ : IsPontryaginBasis ℬ) {U : Set G} (hU : U ∈ ℬ) :
    (ofPontryaginBasis ℬ hℬ).IsOpen U := by
  let _ := hℬ.toGroupFilterBasis.topology
  change @_root_.IsOpen G hℬ.toGroupFilterBasis.topology U; rw [isOpen_iff_mem_nhds]
  exact fun x hx ↦ (hℬ.toGroupFilterBasis.nhds_hasBasis x).mem_iff.mpr (hℬ.2.2.2.2.1 U hU x hx)
/-- Uniqueness of a group topology with a given identity neighborhood basis `ℬ`. -/
@[to_additive] theorem eq_of_hasBasis_nhds_one {τ σ : GroupTopologyLattice G} {ℬ : Set (Set G)}
    (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ) id) (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ) id) : τ = σ :=
  eq_iff_nhds_one.mpr (hτ.eq_of_same_basis hσ)
@[to_additive] theorem eq_ofPontryaginBasis_of_hasBasis_nhds_one {τ : GroupTopologyLattice G}
    {ℬ : Set (Set G)} (hℬ : IsPontryaginBasis ℬ)
    (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ) id) : τ = ofPontryaginBasis ℬ hℬ :=
  eq_of_hasBasis_nhds_one hτ (ofPontryaginBasis_hasBasis_nhds_one ℬ hℬ)
/-- General filter-basis counterpart of Pontryagin's principle (without requiring openness of basis
members). -/
@[to_additive] theorem exists_hasBasis_nhds_one_iff {ℬ : Set (Set G)} (h_ne : ℬ.Nonempty)
    (h_one : ∀ U ∈ ℬ, (1 : G) ∈ U) :
    (∃ τ : GroupTopologyLattice G, (τ.nhds 1).HasBasis (· ∈ ℬ) id) ↔
      (∀ U ∈ ℬ, ∃ V ∈ ℬ, V * V ⊆ U) ∧ (∀ U ∈ ℬ, ∃ V ∈ ℬ, V⁻¹ ⊆ U) ∧
        (∀ U ∈ ℬ, ∀ x : G, ∃ V ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' V ⊆ U) ∧
        (∀ U ∈ ℬ, ∀ V ∈ ℬ, ∃ W ∈ ℬ, W ⊆ U ∩ V) := by
  refine ⟨fun ⟨τ, hbas⟩ ↦ ?_, fun ⟨h_mul, h_inv, h_conj, h_inter⟩ ↦ ?_⟩
  · let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
    refine ⟨fun U hU ↦ ?_, fun U hU ↦ ?_, fun U hU x ↦ ?_, fun U hU V hV ↦
      hbas.mem_iff.mp (Filter.inter_mem (hbas.mem_of_mem hU) (hbas.mem_of_mem hV))⟩
    · obtain ⟨W, hW, hWU⟩ := exists_nhds_one_mul_subset τ (hbas.mem_of_mem hU)
      obtain ⟨V, hV, hVW⟩ := hbas.mem_iff.mp hW
      exact ⟨V, hV, (mul_subset_mul hVW hVW).trans hWU⟩
    · obtain ⟨V, hV, hVU⟩ := hbas.mem_iff.mp (inv_mem_nhds_one G (hbas.mem_of_mem hU))
      exact ⟨V, hV, Set.inv_subset.mpr hVU⟩
    · have hU' : U ∈ 𝓝 (1 : G) := hbas.mem_of_mem hU
      obtain ⟨V, hV, hVU⟩ := hbas.mem_iff.mp
        ((IsTopologicalGroup.continuous_conj x).continuousAt (by simpa using hU'))
      exact ⟨V, hV, image_subset_iff.mpr hVU⟩
  · let B : GroupFilterBasis G :=
      { sets := ℬ, nonempty := h_ne, one' := fun {U} hU ↦ h_one U hU
        mul' := fun {U} hU ↦ h_mul U hU, inter_sets := fun {U V} hU hV ↦ h_inter U hU V hV
        inv' := fun {U} hU ↦ let ⟨V, hV, hVU⟩ := h_inv U hU
          ⟨V, hV, fun _ hx ↦ hVU (Set.inv_mem_inv.mpr hx)⟩
        conj' := fun x₀ {U} hU ↦ let ⟨V, hV, hVU⟩ := h_conj U hU x₀
          ⟨V, hV, fun x hx ↦ hVU ⟨x, hx, rfl⟩⟩ }
    exact ⟨mk' B.topology B.isTopologicalGroup, B.nhds_one_hasBasis⟩
/-- Pontryagin's open neighborhood-basis theorem: `ℬ` is a basis of open neighborhoods of `1` for
some `τ : GroupTopologyLattice G` iff `GroupTopologyLattice.IsPontryaginBasis ℬ` holds. -/
@[to_additive] theorem exists_isOpen_and_hasBasis_nhds_one_iff {ℬ : Set (Set G)} :
    (∃ τ : GroupTopologyLattice G, (∀ U ∈ ℬ, τ.IsOpen U) ∧ (τ.nhds 1).HasBasis (· ∈ ℬ) id) ↔
      IsPontryaginBasis ℬ := by
  refine ⟨fun ⟨τ, hopen, hbas⟩ ↦ ?_,
    fun hℬ ↦ ⟨ofPontryaginBasis ℬ hℬ, fun U hU ↦ ofPontryaginBasis_isOpen ℬ hℬ hU,
      ofPontryaginBasis_hasBasis_nhds_one ℬ hℬ⟩⟩
  have h_ne : ℬ.Nonempty := ⟨_, (hbas.mem_iff.mp univ_mem).choose_spec.1⟩
  have h_one : ∀ U ∈ ℬ, (1 : G) ∈ U := fun U hU ↦
    @mem_of_mem_nhds G τ.toTopSpace 1 U (hbas.mem_of_mem hU)
  obtain ⟨h_mul, h_inv, h_conj, h_inter⟩ :=
    (exists_hasBasis_nhds_one_iff h_ne h_one).mp ⟨τ, hbas⟩
  refine ⟨h_ne, h_one, h_mul, h_inv, fun U hU x hx ↦ ?_, h_conj, h_inter⟩
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  have hxU : U ∈ 𝓝 x := (hopen U hU).mem_nhds hx
  rwa [← map_mul_left_nhds_one x, ← nhds_def, (hbas.map (fun v ↦ x * v)).mem_iff] at hxU
/-- Hausdorffness criterion via an identity neighborhood basis: if `(τ.nhds 1).HasBasis (· ∈ ℬ) id`,
then `τ.IsHausdorff` holds iff `⋂₀ ℬ = {1}`. -/
@[to_additive] theorem isHausdorff_iff_sInter_eq_singleton_of_hasBasis_nhds_one
    {τ : GroupTopologyLattice G} {ℬ : Set (Set G)} (hbas : (τ.nhds 1).HasBasis (· ∈ ℬ) id) :
    τ.IsHausdorff ↔ ⋂₀ ℬ = {(1 : G)} := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [isHausdorff_def, IsTopologicalGroup.t2Space_iff_one_closed, ← closure_eq_iff_isClosed,
    R0Space.closure_singleton, ← nhds_def, hbas.ker, sInter_eq_biInter]; rfl
/-- Hausdorffness criterion for `ofPontryaginBasis ℬ hℬ`: `(ofPontryaginBasis ℬ hℬ).IsHausdorff`
iff `⋂₀ ℬ = {1}`. -/
@[to_additive (attr := simp, grind =)]
theorem ofPontryaginBasis_isHausdorff_iff (ℬ : Set (Set G))
    (hℬ : IsPontryaginBasis ℬ) :
    (ofPontryaginBasis ℬ hℬ).IsHausdorff ↔ ⋂₀ ℬ = {(1 : G)} :=
  isHausdorff_iff_sInter_eq_singleton_of_hasBasis_nhds_one
    (ofPontryaginBasis_hasBasis_nhds_one ℬ hℬ)
end Pontryagin

section SubspaceAndQuotient
variable {G H : Type*} [Group G] [Group H]
/-- Pullback (induced) group topology along a group homomorphism `f : G →* H`. -/
@[to_additive /-- Pullback (induced) additive group topology along `f : G →+ H`. -/]
def comapHom (f : G →* H) (τ : GroupTopologyLattice H) : GroupTopologyLattice G :=
  mk' (τ.toTopSpace.induced f)
    (let _ := τ.toTopSpace; let _ := τ.toTopSpace.induced f
     have : IsTopologicalGroup H := τ.isTopologicalGroup_toTopSpace
     IsInducing.isTopologicalGroup f ⟨rfl⟩)
@[to_additive] lemma comapHom_def (f : G →* H) (τ : GroupTopologyLattice H) :
    comapHom f τ = mk' (τ.toTopSpace.induced f)
      (let _ := τ.toTopSpace; let _ := τ.toTopSpace.induced f
       have : IsTopologicalGroup H := τ.isTopologicalGroup_toTopSpace
       IsInducing.isTopologicalGroup f ⟨rfl⟩) := rfl
@[to_additive (attr := simp, grind =)]
lemma comapHom_toTopSpace (f : G →* H) (τ : GroupTopologyLattice H) :
    (comapHom f τ).toTopSpace = τ.toTopSpace.induced f := rfl
@[to_additive] lemma comapHom_isOpen_iff (f : G →* H) (τ : GroupTopologyLattice H) {U : Set G} :
    (comapHom f τ).IsOpen U ↔ ∃ V : Set H, τ.IsOpen V ∧ f ⁻¹' V = U :=
  @isOpen_induced_iff G H τ.toTopSpace U f
@[to_additive (attr := simp, grind =)]
lemma comapHom_nhds (f : G →* H) (τ : GroupTopologyLattice H) (x : G) :
    (comapHom f τ).nhds x = Filter.comap f (τ.nhds (f x)) := @nhds_induced H G τ.toTopSpace f x
@[to_additive (attr := simp, grind =)]
theorem comapHom_sup (f : G →* H) (σ τ : GroupTopologyLattice H) :
    comapHom f (σ ⊔ τ) = comapHom f σ ⊔ comapHom f τ := toTopSpace_injective induced_inf
/-- Subspace group topology $\tau\restriction_N$ induced on a subgroup `N : Subgroup G`. -/
@[to_additive /-- Subspace additive group topology $\tau\restriction_N$ induced on
`N : AddSubgroup G`. -/]
def restrict (τ : GroupTopologyLattice G) (N : Subgroup G) : GroupTopologyLattice N :=
  comapHom N.subtype τ
@[to_additive] lemma restrict_def (τ : GroupTopologyLattice G) (N : Subgroup G) :
    τ.restrict N = comapHom N.subtype τ := rfl
@[to_additive (attr := simp, grind =)]
lemma restrict_toTopSpace (τ : GroupTopologyLattice G) (N : Subgroup G) :
    (τ.restrict N).toTopSpace = τ.toTopSpace.induced ((↑) : N → G) := rfl
@[to_additive] lemma restrict_isOpen_iff (τ : GroupTopologyLattice G) (N : Subgroup G)
    {U : Set N} : (τ.restrict N).IsOpen U ↔ ∃ V : Set G, τ.IsOpen V ∧ ((↑) : N → G) ⁻¹' V = U :=
  @isOpen_induced_iff N G τ.toTopSpace U ((↑) : N → G)
@[to_additive (attr := simp, grind =)]
lemma restrict_nhds (τ : GroupTopologyLattice G) (N : Subgroup G) (x : N) :
    (τ.restrict N).nhds x = Filter.comap ((↑) : N → G) (τ.nhds x) :=
  @nhds_induced G N τ.toTopSpace ((↑) : N → G) x
/-- Quotient topology $\tau / N$ on the left-coset space `G ⧸ N` coinduced from `τ.toTopSpace` via
`((↑) : G → G ⧸ N)` (defined for any subgroup `N`, not necessarily normal). -/
@[to_additive (attr := instance_reducible) /-- Quotient topology $\tau / N$ on the coset space
`G ⧸ N` coinduced from `τ.toTopSpace` via `((↑) : G → G ⧸ N)`. -/]
def quotientCosetSpace (τ : GroupTopologyLattice G) (N : Subgroup G) :
    TopologicalSpace (G ⧸ N) := @QuotientGroup.instTopologicalSpace G τ.toTopSpace _ N
@[to_additive] lemma quotientCosetSpace_def (τ : GroupTopologyLattice G) (N : Subgroup G) :
    τ.quotientCosetSpace N = τ.toTopSpace.coinduced ((↑) : G → G ⧸ N) := rfl
/-- For any `τ : GroupTopologyLattice G` and any (not necessarily normal) subgroup `N : Subgroup G`,
the canonical coset projection `((↑) : G → G ⧸ N)` is an open map onto `τ.quotientCosetSpace N`. -/
@[to_additive] theorem isOpenMap_quotient_mk (τ : GroupTopologyLattice G) (N : Subgroup G) :
    @IsOpenMap G (G ⧸ N) τ.toTopSpace (τ.quotientCosetSpace N) ((↑) : G → G ⧸ N) := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  exact QuotientGroup.isOpenMap_coe
@[to_additive] theorem nhds_quotientCosetSpace (τ : GroupTopologyLattice G) (N : Subgroup G)
    (x : G) : @_root_.nhds (G ⧸ N) (τ.quotientCosetSpace N) (x : G ⧸ N) =
      Filter.map ((↑) : G → G ⧸ N) (τ.nhds x) := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  exact QuotientGroup.nhds_eq N x
/-- Quotient group topology $\tau / N \in \mathcal{L}_{G/N}$ induced on `G ⧸ N` by a normal
subgroup `N : Subgroup G`. -/
@[to_additive /-- Quotient additive group topology $\tau / N \in \mathcal{L}_{G/N}$ induced on
`G ⧸ N` by a normal additive subgroup `N : AddSubgroup G`. -/]
def quotient (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    GroupTopologyLattice (G ⧸ N) :=
  mk' (τ.quotientCosetSpace N)
    (let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
     QuotientGroup.instIsTopologicalGroup N)
@[to_additive] lemma quotient_def (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    τ.quotient N = mk' (τ.quotientCosetSpace N)
      (let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
       QuotientGroup.instIsTopologicalGroup N) := rfl
@[to_additive (attr := simp, grind =)]
lemma quotient_toTopSpace (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    (τ.quotient N).toTopSpace = τ.quotientCosetSpace N := rfl
@[to_additive (attr := simp, grind =)]
lemma quotient_isOpen_iff (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal]
    {V : Set (G ⧸ N)} :
    (τ.quotient N).IsOpen V ↔ τ.IsOpen (((↑) : G → G ⧸ N) ⁻¹' V) := Iff.rfl
@[to_additive (attr := simp, grind =)]
lemma quotient_nhds_mk (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] (x : G) :
    (τ.quotient N).nhds (x : G ⧸ N) = Filter.map ((↑) : G → G ⧸ N) (τ.nhds x) :=
  nhds_quotientCosetSpace τ N x
@[to_additive] theorem hasBasis_quotient_nhds_one {τ : GroupTopologyLattice G} (N : Subgroup G)
    [N.Normal] {ℬ : Set (Set G)} (hbas : (τ.nhds 1).HasBasis (· ∈ ℬ) id) :
    ((τ.quotient N).nhds 1).HasBasis (· ∈ ℬ) (fun U ↦ ((↑) : G → G ⧸ N) '' U) := by
  change ((τ.quotient N).nhds ((1 : G) : G ⧸ N)).HasBasis _ _
  rw [quotient_nhds_mk]; exact hbas.map ((↑) : G → G ⧸ N)
/-- Galois connection between pullback along `QuotientGroup.mk' N` and `quotient · N`. -/
@[to_additive] theorem comapHom_mk'_le_iff (N : Subgroup G) [N.Normal]
    (σ : GroupTopologyLattice (G ⧸ N)) (τ : GroupTopologyLattice G) :
    comapHom (QuotientGroup.mk' N) σ ≤ τ ↔ σ ≤ τ.quotient N := by
  rw [le_iff_isOpen, le_iff_isOpen]
  refine ⟨fun h V hV ↦ (quotient_isOpen_iff τ N).mpr
    (h _ ((comapHom_isOpen_iff (QuotientGroup.mk' N) σ).mpr ⟨V, hV, rfl⟩)), fun h U hU ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := (comapHom_isOpen_iff (QuotientGroup.mk' N) σ).mp hU
  exact (quotient_isOpen_iff τ N).mp (h V hV)
@[to_additive (attr := simp, grind =)]
theorem quotient_comapHom_mk' (N : Subgroup G) [N.Normal] (σ : GroupTopologyLattice (G ⧸ N)) :
    (comapHom (QuotientGroup.mk' N) σ).quotient N = σ := by
  apply ext_isOpen; intro V; rw [quotient_isOpen_iff, comapHom_isOpen_iff]
  exact ⟨fun ⟨_, hW, hpre⟩ ↦ (QuotientGroup.mk_surjective (s := N)).preimage_injective hpre ▸ hW,
    fun hV ↦ ⟨V, hV, rfl⟩⟩
/-- Merzon's lemma: for any group `G` and any (not necessarily normal) subgroup `N : Subgroup G`,
if `σ ≤ τ`, `σ.restrict N = τ.restrict N`, and `σ.quotientCosetSpace N = τ.quotientCosetSpace N`,
then `σ = τ`. -/
@[to_additive] theorem eq_of_le_of_restrict_eq_of_quotientCosetSpace_eq {N : Subgroup G}
    {σ τ : GroupTopologyLattice G} (hle : σ ≤ τ) (hres : σ.restrict N = τ.restrict N)
    (hquot : σ.quotientCosetSpace N = τ.quotientCosetSpace N) : σ = τ := by
  refine le_antisymm hle (le_iff_nhds_one.mpr fun U hU ↦ ?_)
  obtain ⟨V₁, hV₁, hV₁_mul⟩ := exists_nhds_one_mul_subset τ hU
  have hV₁_res : ((↑) : N → G) ⁻¹' V₁ ∈ (σ.restrict N).nhds 1 := by
    rw [hres, restrict_nhds]; exact Filter.preimage_mem_comap hV₁
  rw [restrict_nhds, Filter.mem_comap] at hV₁_res; obtain ⟨W₁, hW₁, hW₁_sub⟩ := hV₁_res
  obtain ⟨W₂, hW₂, hW₂_mul⟩ := exists_nhds_one_mul_subset σ hW₁
  have hW₂_inv : W₂⁻¹ ∈ σ.nhds 1 := by
    let _ := σ.toTopSpace; have : IsTopologicalGroup G := σ.isTopologicalGroup_toTopSpace
    exact inv_mem_nhds_one G hW₂
  let W₀ : Set G := W₂ ∩ W₂⁻¹; have hW₀ : W₀ ∈ σ.nhds 1 := Filter.inter_mem hW₂ hW₂_inv
  have hV₂_τ : V₁ ∩ W₀ ∈ τ.nhds 1 := Filter.inter_mem hV₁ (le_iff_nhds_one.mp hle hW₀)
  let π : G → G ⧸ N := (↑)
  have hmap_eq : Filter.map π (τ.nhds 1) = Filter.map π (σ.nhds 1) :=
    (nhds_quotientCosetSpace τ N 1).symm.trans (hquot ▸ nhds_quotientCosetSpace σ N 1)
  have hπV₂ : π '' (V₁ ∩ W₀) ∈ Filter.map π (τ.nhds 1) := Filter.image_mem_map hV₂_τ
  rw [hmap_eq, Filter.mem_map] at hπV₂
  refine Filter.mem_of_superset (Filter.inter_mem hW₀ hπV₂) ?_
  rintro g ⟨hgW₀, v, ⟨hvV₁, hvW₀⟩, hπvg⟩
  have hvgN : v⁻¹ * g ∈ N := QuotientGroup.eq.mp hπvg
  have hv_inv : v⁻¹ ∈ W₂ := by simp [Set.mem_inv.mp hvW₀.2]
  have hvgV₁ : v⁻¹ * g ∈ V₁ := hW₁_sub (a := ⟨v⁻¹ * g, hvgN⟩) (hW₂_mul (mul_mem_mul hv_inv hgW₀.1))
  simpa only [mul_inv_cancel_left] using hV₁_mul (mul_mem_mul hvV₁ hvgV₁)
@[to_additive] theorem eq_of_le_of_restrict_eq_of_quotient_eq {N : Subgroup G} [N.Normal]
    {σ τ : GroupTopologyLattice G} (hle : σ ≤ τ) (hres : σ.restrict N = τ.restrict N)
    (hquot : σ.quotient N = τ.quotient N) : σ = τ :=
  eq_of_le_of_restrict_eq_of_quotientCosetSpace_eq hle hres (congrArg toTopSpace hquot)
end SubspaceAndQuotient

section LatticeBasesAndModularity
variable {G : Type*} [Group G]
/-- If `ℬ_σ` and `ℬ_τ` are neighborhood bases at `1` for `σ` and `τ`, then
`{U ∩ V | U ∈ ℬ_σ, V ∈ ℬ_τ}` is a neighborhood basis at `1` for `σ ⊔ τ`. -/
@[to_additive] theorem hasBasis_sup {σ τ : GroupTopologyLattice G} {ℬ_σ ℬ_τ : Set (Set G)}
    (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ_σ) id) (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ_τ) id) :
    ((σ ⊔ τ).nhds 1).HasBasis (· ∈ Set.image2 (· ∩ ·) ℬ_σ ℬ_τ) id := by
  rw [sup_nhds]; refine ⟨fun S ↦ ?_⟩; rw [(hσ.inf hτ).mem_iff]
  simp only [Prod.exists, mem_image2, id_eq]
  exact ⟨fun ⟨U, V, ⟨hU, hV⟩, hsub⟩ ↦ ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hsub⟩,
    fun ⟨_, ⟨U, hU, V, hV, rfl⟩, hsub⟩ ↦ ⟨U, V, ⟨hU, hV⟩, hsub⟩⟩
/-- If `Subgroup.center G` is open in either `σ` or `τ`, and `ℬ_σ`, `ℬ_τ` are neighborhood bases at
`1` for `σ` and `τ`, then `{U * V | U ∈ ℬ_σ, V ∈ ℬ_τ}` is a neighborhood basis at `1` for `σ ⊓ τ`.
-/
@[to_additive] theorem hasBasis_inf_of_isOpen_center {σ τ : GroupTopologyLattice G}
    {ℬ_σ ℬ_τ : Set (Set G)}
    (hZ : σ.IsOpen (Subgroup.center G : Set G) ∨ τ.IsOpen (Subgroup.center G : Set G))
    (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ_σ) id) (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ_τ) id) :
    ((σ ⊓ τ).nhds 1).HasBasis (· ∈ Set.image2 (· * ·) ℬ_σ ℬ_τ) id := by
  let Z : Set G := (Subgroup.center G : Set G); let ℬ : Set (Set G) := Set.image2 (· * ·) ℬ_σ ℬ_τ
  have hσ_one : ∀ U ∈ ℬ_σ, (1 : G) ∈ U := fun U hU ↦
    @mem_of_mem_nhds G σ.toTopSpace 1 U (hσ.mem_of_mem hU)
  have hτ_one : ∀ V ∈ ℬ_τ, (1 : G) ∈ V := fun V hV ↦
    @mem_of_mem_nhds G τ.toTopSpace 1 V (hτ.mem_of_mem hV)
  have h_ne : ℬ.Nonempty :=
    let ⟨U, hU, _⟩ := hσ.mem_iff.mp univ_mem; let ⟨V, hV, _⟩ := hτ.mem_iff.mp univ_mem
    ⟨U * V, U, hU, V, hV, rfl⟩
  have h_one : ∀ W ∈ ℬ, (1 : G) ∈ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩; exact ⟨1, hσ_one U hU, 1, hτ_one V hV, mul_one 1⟩
  obtain ⟨hσ_mul, hσ_inv, hσ_conj, hσ_inter⟩ :=
    (exists_hasBasis_nhds_one_iff ⟨_, (hσ.mem_iff.mp univ_mem).choose_spec.1⟩ hσ_one).mp ⟨σ, hσ⟩
  obtain ⟨hτ_mul, hτ_inv, hτ_conj, hτ_inter⟩ :=
    (exists_hasBasis_nhds_one_iff ⟨_, (hτ.mem_iff.mp univ_mem).choose_spec.1⟩ hτ_one).mp ⟨τ, hτ⟩
  have hZ_mem : Z ∈ σ.nhds 1 ∨ Z ∈ τ.nhds 1 := hZ.imp
    (fun hZσ ↦ by let _ := σ.toTopSpace; exact hZσ.mem_nhds (Subgroup.one_mem _))
    (fun hZτ ↦ by let _ := τ.toTopSpace; exact hZτ.mem_nhds (Subgroup.one_mem _))
  have h_comm : ∀ U₀ ∈ ℬ_σ, ∀ V₀ ∈ ℬ_τ, ∃ U' ∈ ℬ_σ, ∃ V' ∈ ℬ_τ,
      U' ⊆ U₀ ∧ V' ⊆ V₀ ∧ ∀ u ∈ U', ∀ v ∈ V', u * v = v * u := fun U₀ hU₀ V₀ hV₀ ↦ hZ_mem.elim
    (fun hZσ ↦ let ⟨U', hU', hsub⟩ := hσ.mem_iff.mp (Filter.inter_mem (hσ.mem_of_mem hU₀) hZσ)
      ⟨U', hU', V₀, hV₀, fun _ hu ↦ (hsub hu).1, Subset.rfl,
        fun _ hu v _ ↦ (Subgroup.mem_center_iff.mp (hsub hu).2 v).symm⟩)
    (fun hZτ ↦ let ⟨V', hV', hsub⟩ := hτ.mem_iff.mp (Filter.inter_mem (hτ.mem_of_mem hV₀) hZτ)
      ⟨U₀, hU₀, V', hV', Subset.rfl, fun _ hv ↦ (hsub hv).1,
        fun u _ _ hv ↦ Subgroup.mem_center_iff.mp (hsub hv).2 u⟩)
  have h_mul : ∀ W ∈ ℬ, ∃ W' ∈ ℬ, W' * W' ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    obtain ⟨U₁, hU₁, hU₁_mul⟩ := hσ_mul U hU; obtain ⟨V₁, hV₁, hV₁_mul⟩ := hτ_mul V hV
    obtain ⟨U', hU', V', hV', hU'_sub, hV'_sub, hcomm⟩ := h_comm U₁ hU₁ V₁ hV₁
    refine ⟨U' * V', ⟨U', hU', V', hV', rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, _, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩; dsimp only
    have hprod : (u₁ * v₁) * (u₂ * v₂) = (u₁ * u₂) * (v₁ * v₂) := by
      simp [mul_assoc, ← mul_assoc v₁ u₂, (hcomm u₂ hu₂ v₁ hv₁).symm]
    rw [hprod]; exact mul_mem_mul (hU₁_mul (mul_mem_mul (hU'_sub hu₁) (hU'_sub hu₂)))
      (hV₁_mul (mul_mem_mul (hV'_sub hv₁) (hV'_sub hv₂)))
  have h_inv : ∀ W ∈ ℬ, ∃ W' ∈ ℬ, W'⁻¹ ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    obtain ⟨U₁, hU₁, hU₁_inv⟩ := hσ_inv U hU; obtain ⟨V₁, hV₁, hV₁_inv⟩ := hτ_inv V hV
    obtain ⟨U', hU', V', hV', hU'_sub, hV'_sub, hcomm⟩ := h_comm U₁ hU₁ V₁ hV₁
    refine ⟨U' * V', ⟨U', hU', V', hV', rfl⟩, fun y hy ↦ ?_⟩; dsimp only
    obtain ⟨u, hu, v, hv, hy_eq⟩ := Set.mem_inv.mp hy; dsimp only at hy_eq
    have hinv_comm : v⁻¹ * u⁻¹ = u⁻¹ * v⁻¹ := by
      simpa only [mul_inv_rev] using congrArg Inv.inv (hcomm u hu v hv)
    have hy_val : y = u⁻¹ * v⁻¹ := by rw [← inv_inv y, ← hy_eq, mul_inv_rev, hinv_comm]
    rw [hy_val]; exact mul_mem_mul (hU₁_inv (Set.inv_mem_inv.mpr (hU'_sub hu)))
      (hV₁_inv (Set.inv_mem_inv.mpr (hV'_sub hv)))
  have h_conj : ∀ W ∈ ℬ, ∀ x : G, ∃ W' ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' W' ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩ x
    obtain ⟨U', hU', hU'_conj⟩ := hσ_conj U hU x; obtain ⟨V', hV', hV'_conj⟩ := hτ_conj V hV x
    refine ⟨U' * V', ⟨U', hU', V', hV', rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩; dsimp only
    have hcalc : x * (u * v) * x⁻¹ = (x * u * x⁻¹) * (x * v * x⁻¹) := by simp [mul_assoc]
    rw [hcalc]; exact mul_mem_mul (hU'_conj ⟨u, hu, rfl⟩) (hV'_conj ⟨v, hv, rfl⟩)
  have h_inter : ∀ W₁ ∈ ℬ, ∀ W₂ ∈ ℬ, ∃ W₃ ∈ ℬ, W₃ ⊆ W₁ ∩ W₂ := by
    rintro _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, rfl⟩
    obtain ⟨U₃, hU₃, hU₃_sub⟩ := hσ_inter U₁ hU₁ U₂ hU₂
    obtain ⟨V₃, hV₃, hV₃_sub⟩ := hτ_inter V₁ hV₁ V₂ hV₂
    refine ⟨U₃ * V₃, ⟨U₃, hU₃, V₃, hV₃, rfl⟩, subset_inter
      (mul_subset_mul (hU₃_sub.trans inter_subset_left) (hV₃_sub.trans inter_subset_left))
      (mul_subset_mul (hU₃_sub.trans inter_subset_right) (hV₃_sub.trans inter_subset_right))⟩
  obtain ⟨μ, hμ_bas⟩ :=
    (exists_hasBasis_nhds_one_iff h_ne h_one).mpr ⟨h_mul, h_inv, h_conj, h_inter⟩
  have hμ_le_σ : μ ≤ σ := le_iff_nhds_one.mpr fun S hS ↦
    let ⟨_, ⟨U, hU, V, hV, hUV⟩, hsub⟩ := hμ_bas.mem_iff.mp hS
    Filter.mem_of_superset (hσ.mem_of_mem hU) fun u hu ↦
      hsub (hUV ▸ ⟨u, hu, 1, hτ_one V hV, mul_one u⟩)
  have hμ_le_τ : μ ≤ τ := le_iff_nhds_one.mpr fun S hS ↦
    let ⟨_, ⟨U, hU, V, hV, hUV⟩, hsub⟩ := hμ_bas.mem_iff.mp hS
    Filter.mem_of_superset (hτ.mem_of_mem hV) fun v hv ↦
      hsub (hUV ▸ ⟨1, hσ_one U hU, v, hv, one_mul v⟩)
  have hinf_le_μ : σ ⊓ τ ≤ μ := le_iff_nhds_one.mpr fun S hS ↦ by
    obtain ⟨M, hM, hMM⟩ := exists_nhds_one_mul_subset (σ ⊓ τ) hS
    obtain ⟨U, hU, hUM⟩ := hσ.mem_iff.mp (le_iff_nhds_one.mp inf_le_left hM)
    obtain ⟨V, hV, hVM⟩ := hτ.mem_iff.mp (le_iff_nhds_one.mp inf_le_right hM)
    exact hμ_bas.mem_iff.mpr ⟨U * V, ⟨U, hU, V, hV, rfl⟩, (mul_subset_mul hUM hVM).trans hMM⟩
  rwa [← le_antisymm (le_inf hμ_le_σ hμ_le_τ) hinf_le_μ]
@[to_additive] theorem hasBasis_inf_commGroup {H : Type*} [CommGroup H]
    {σ τ : GroupTopologyLattice H} {ℬ_σ ℬ_τ : Set (Set H)}
    (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ_σ) id) (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ_τ) id) :
    ((σ ⊓ τ).nhds 1).HasBasis (· ∈ Set.image2 (· * ·) ℬ_σ ℬ_τ) id := by
  apply hasBasis_inf_of_isOpen_center _ hσ hτ
  left; rw [Subgroup.center_eq_top, Subgroup.coe_top, isOpen_def]; exact @isOpen_univ H σ.toTopSpace
/-- Subgroup restriction commutes with binary joins:
`(σ ⊔ τ).restrict N = σ.restrict N ⊔ τ.restrict N`. -/
@[to_additive (attr := simp, grind =)]
theorem restrict_sup (σ τ : GroupTopologyLattice G) (N : Subgroup G) :
    (σ ⊔ τ).restrict N = σ.restrict N ⊔ τ.restrict N := comapHom_sup N.subtype σ τ
/-- Quotient by a normal subgroup commutes with binary meets:
`(σ ⊓ τ).quotient N = σ.quotient N ⊓ τ.quotient N`. -/
@[to_additive (attr := simp, grind =)]
theorem quotient_inf (σ τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    (σ ⊓ τ).quotient N = σ.quotient N ⊓ τ.quotient N := by
  have hmono : ∀ {α β : GroupTopologyLattice G}, α ≤ β → α.quotient N ≤ β.quotient N := fun h ↦
    (comapHom_mk'_le_iff N _ _).mp (((comapHom_mk'_le_iff N _ _).mpr le_rfl).trans h)
  refine le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
  simpa [quotient_comapHom_mk'] using hmono (le_inf
    ((comapHom_mk'_le_iff N _ _).mpr inf_le_left) ((comapHom_mk'_le_iff N _ _).mpr inf_le_right))
end LatticeBasesAndModularity

/-- Lamper's modularity theorem: for any commutative group `G`, `GroupTopologyLattice G` is a
modular lattice. -/
@[to_additive /-- Lamper's modularity theorem for additive groups: for any commutative additive
group `G`, `AddGroupTopologyLattice G` is a modular lattice. -/]
theorem isModularLattice_of_commGroup (G : Type*) [CommGroup G] :
    IsModularLattice (GroupTopologyLattice G) := by
  refine ⟨fun {α} β {γ} hαγ ↦ le_iff_nhds_one.mpr fun S hS ↦ ?_⟩
  have hbas_lhs := hasBasis_inf_commGroup
    (hasBasis_sup (α.nhds 1).basis_sets (β.nhds 1).basis_sets)
    (γ.nhds 1).basis_sets
  have hbas_rhs := hasBasis_sup (α.nhds 1).basis_sets
    (hasBasis_inf_commGroup (β.nhds 1).basis_sets (γ.nhds 1).basis_sets)
  obtain ⟨_, ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩, hABC_sub⟩ := hbas_lhs.mem_iff.mp hS
  obtain ⟨A₁, hA₁, hA₁_sub⟩ := exists_nhds_one_mul_subset α hA
  have hA₁_inv : A₁⁻¹ ∈ α.nhds 1 := by
    let _ := α.toTopSpace; have : IsTopologicalGroup G := α.isTopologicalGroup_toTopSpace
    exact inv_mem_nhds_one G hA₁
  have hC' : C ∩ A₁⁻¹ ∈ γ.nhds 1 :=
    Filter.inter_mem hC (le_iff_nhds_one.mp hαγ hA₁_inv)
  refine hbas_rhs.mem_iff.mpr
    ⟨A₁ ∩ (B * (C ∩ A₁⁻¹)), ⟨A₁, hA₁, B * (C ∩ A₁⁻¹), ⟨B, hB, C ∩ A₁⁻¹, hC', rfl⟩, rfl⟩, ?_⟩
  rintro x ⟨hxA₁, b, hbB, c, ⟨hcC, hcA₁⟩, rfl⟩
  have hc_inv : c⁻¹ ∈ A₁ := by simp [Set.mem_inv.mp hcA₁]
  have hbA : b ∈ A := by
    have hprod : (b * c) * c⁻¹ ∈ A₁ * A₁ := mul_mem_mul hxA₁ hc_inv
    rw [mul_inv_cancel_right] at hprod; exact hA₁_sub hprod
  exact hABC_sub (mul_mem_mul ⟨hbA, hbB⟩ hcC)

/-- For any commutative group `G`, `GroupTopologyLattice G` satisfies the Jordan–Hölder chain
condition. -/
@[to_additive] theorem hasJordanHolderChainCondition (G : Type*) [CommGroup G] :
    Order.HasJordanHolderChainCondition (GroupTopologyLattice G) := by
  have _ : IsModularLattice (GroupTopologyLattice G) := isModularLattice_of_commGroup G
  exact Order.hasJordanHolderChainCondition_of_isUpperModularLattice (GroupTopologyLattice G)
end GroupTopologyLattice

end Papers.arxiv_2310_08269
