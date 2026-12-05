module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2310_08269.Preliminaries

/-!
# Semi-Modularity of the Lattice of Group Topologies on Nilpotent Groups

This module formalizes the second half of Section 2 (together with the main nilpotent theorem from
Section 1) of Dekui Peng, *"On The Lattice of Group Topologies"* (`arXiv:2310.08269`), establishing
that for every nilpotent group $G$, the complete lattice $\mathcal{L}_G$ of group topologies is
upper modular (semi-modular) and consequently satisfies the Jordan–Hölder chain condition, so all
finite non-refinable chains between fixed endpoints have equal cardinality.

## Main declarations

- `GroupTopologyLattice.IsCentralSubgroup`, `AddGroupTopologyLattice.IsCentralAddSubgroup`,
  `GroupTopologyLattice.IsCentralSubgroup.of_le_center`,
  `GroupTopologyLattice.isCentralSubgroup_iff`,
  `GroupTopologyLattice.instIsCentralSubgroupCenter`,
  `GroupTopologyLattice.instIsCentralSubgroupBot`,
  `GroupTopologyLattice.instIsModularLatticeOfIsCentral`.
- `GroupTopologyLattice.quotient_sup_comapHom_mk'`,
  `GroupTopologyLattice.restrict_comapHom_mk'`,
  `GroupTopologyLattice.quotient_wcovBy_of_covBy`,
  `GroupTopologyLattice.restrict_wcovBy_of_covBy`,
  `GroupTopologyLattice.covBy_iff_restrict_or_quotient`,
  `GroupTopologyLattice.wcovBy_iff_restrict_or_quotient`.
- `GroupTopologyLattice.hasBasis_inf_of_quotient_le`,
  `GroupTopologyLattice.hasBasis_inf_of_quotient_le_swap`.
- `GroupTopologyLattice.mulNormal`, `AddGroupTopologyLattice.addNormal`,
  `GroupTopologyLattice.hasBasis_mulNormal_of_hasBasis`,
  `GroupTopologyLattice.hasBasis_mulNormal`, `GroupTopologyLattice.restrict_mulNormal`,
  `GroupTopologyLattice.mulNormal_le`, `GroupTopologyLattice.quotient_mulNormal`,
  `GroupTopologyLattice.quotient_sup_mulNormal`.
- `GroupTopologyLattice.quotientIntervalOrderIso`,
  `GroupTopologyLattice.isUpperModularLattice_iff_quotient`.
- `GroupTopologyLattice.instIsUpperModularLatticeOfIsNilpotent`,
  `AddGroupTopologyLattice.instIsUpperModularLatticeOfIsNilpotent`,
  `GroupTopologyLattice.hasJordanHolderChainCondition_of_isNilpotent`,
  `GroupTopologyLattice.finite_and_ncard_eq_of_isNilpotent`,
  `GroupTopologyLattice.isUpperModularLattice_dihedralGroup_four`.

## Source correspondence

In `lattice.tex` (Sections 1 and 2):

- Semi-modularity and equal length of finite non-refinable chains for nilpotent groups
  (`\label{Th00}`, lines 152–160, and Corollary `[Theorem \ref{Th00}]`, lines 601–607):
  `GroupTopologyLattice.instIsUpperModularLatticeOfIsNilpotent`,
  `AddGroupTopologyLattice.instIsUpperModularLatticeOfIsNilpotent`,
  `GroupTopologyLattice.hasJordanHolderChainCondition_of_isNilpotent`,
  `GroupTopologyLattice.finite_and_ncard_eq_of_isNilpotent`.
- Covering preservation under normal quotients and central restrictions (`\label{Le2.2}`,
  lines 335–341): `GroupTopologyLattice.quotient_wcovBy_of_covBy`,
  `GroupTopologyLattice.restrict_wcovBy_of_covBy`.
- Dichotomy for coverings and weak coverings modulo a central subgroup (`\label{Coro2.3}`,
  lines 343–355, and `\label{Re1}`, line 357):
  `GroupTopologyLattice.covBy_iff_restrict_or_quotient`,
  `GroupTopologyLattice.wcovBy_iff_restrict_or_quotient`.
- Identity neighborhood bases of meets when $\sigma / N \leq \tau / N$ for central $N$
  (`\label{Le:June1}`, lines 361–430, and Remark, lines 432–438):
  `GroupTopologyLattice.hasBasis_inf_of_quotient_le`,
  `GroupTopologyLattice.hasBasis_inf_of_quotient_le_swap`.
- Coarse normal-coset topology $\tau^*$ and quotient of joins (`\label{Le:Oct1}`, lines 440–461):
  `GroupTopologyLattice.mulNormal`, `GroupTopologyLattice.hasBasis_mulNormal`,
  `GroupTopologyLattice.restrict_mulNormal`, `GroupTopologyLattice.mulNormal_le`,
  `GroupTopologyLattice.quotient_mulNormal`, `GroupTopologyLattice.quotient_sup_mulNormal`.
- Interval isomorphism $[\tau_0, \tau_N] \simeq \mathcal{L}_{G/N}$ and equivalence of
  semi-modularity between $\mathcal{L}_G$ and $\mathcal{L}_{G/N}$ for central $N$
  (`\label{SemiMod}`, lines 465–599): `GroupTopologyLattice.quotientIntervalOrderIso`,
  `GroupTopologyLattice.isUpperModularLattice_iff_quotient`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2310_08269

namespace GroupTopologyLattice

/-- A subgroup `N` of `G` is central if `N ≤ Subgroup.center G` (which implies `N.Normal`). -/
class IsCentralSubgroup {G : Type*} [Group G] (N : Subgroup G) : Prop extends N.Normal where
  /-- The subgroup `N` is contained in the center of `G`. -/
  le_center : N ≤ Subgroup.center G

end GroupTopologyLattice

namespace AddGroupTopologyLattice

/-- An additive subgroup `N` of `G` is central if `N ≤ AddSubgroup.center G` (which implies
`N.Normal`). -/
class IsCentralAddSubgroup {G : Type*} [AddGroup G] (N : AddSubgroup G) :
    Prop extends N.Normal where
  /-- The additive subgroup `N` is contained in the center of `G`. -/
  le_center : N ≤ AddSubgroup.center G

attribute [to_additive existing] GroupTopologyLattice.IsCentralSubgroup

end AddGroupTopologyLattice

namespace GroupTopologyLattice

/-- Construct `IsCentralSubgroup N` from the inclusion `N ≤ Subgroup.center G`. -/
@[to_additive /-- Construct `IsCentralAddSubgroup N` from `N ≤ AddSubgroup.center G`. -/]
theorem IsCentralSubgroup.of_le_center {G : Type*} [Group G] {N : Subgroup G}
    (h : N ≤ Subgroup.center G) : IsCentralSubgroup N :=
  { conj_mem := fun n hn g ↦ by
      have hcomm : g * n = n * g := Subgroup.mem_center_iff.mp (h hn) g
      rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    le_center := h }

@[to_additive (attr := simp, grind =)]
lemma isCentralSubgroup_iff {G : Type*} [Group G] {N : Subgroup G} :
    IsCentralSubgroup N ↔ N ≤ Subgroup.center G :=
  ⟨fun h ↦ h.le_center, IsCentralSubgroup.of_le_center⟩

/-- The center `Subgroup.center G` of any group `G` is a central subgroup. -/
@[to_additive /-- The center `AddSubgroup.center G` of any additive group `G` is a central additive
subgroup. -/]
instance instIsCentralSubgroupCenter (G : Type*) [Group G] :
    IsCentralSubgroup (Subgroup.center G) :=
  IsCentralSubgroup.of_le_center le_rfl

/-- The trivial subgroup `⊥` of any group `G` is a central subgroup. -/
@[to_additive /-- The trivial additive subgroup `⊥` of any additive group `G` is a central additive
subgroup. -/]
instance instIsCentralSubgroupBot (G : Type*) [Group G] : IsCentralSubgroup (⊥ : Subgroup G) :=
  IsCentralSubgroup.of_le_center bot_le

@[to_additive]
private lemma IsCentralSubgroup.comm_of_mem {G : Type*} [Group G] {N : Subgroup G}
    [IsCentralSubgroup N] {n : G} (hn : n ∈ N) (g : G) : g * n = n * g :=
  Subgroup.mem_center_iff.mp (IsCentralSubgroup.le_center hn) g

section Helpers

variable {G : Type*} [Group G]

@[to_additive]
private lemma exists_nhds_one_mul_subset_local (τ : GroupTopologyLattice G) {U : Set G}
    (hU : U ∈ τ.nhds 1) : ∃ V ∈ τ.nhds 1, V * V ⊆ U := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [nhds_def] at hU ⊢
  have hcont : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 (1, 1) :=
    continuous_mul.continuousAt (by simpa using hU)
  rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hcont
  obtain ⟨V, hV, hV_sub⟩ := hcont
  exact ⟨V, hV, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hV_sub (mk_mem_prod ha hb)⟩

@[to_additive]
private lemma inv_mem_nhds_one_local (τ : GroupTopologyLattice G) {U : Set G}
    (hU : U ∈ τ.nhds 1) : U⁻¹ ∈ τ.nhds 1 := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [nhds_def] at hU ⊢
  exact inv_mem_nhds_one G hU

@[to_additive]
private lemma one_mem_of_mem_nhds_one (τ : GroupTopologyLattice G) {U : Set G}
    (hU : U ∈ τ.nhds 1) : (1 : G) ∈ U :=
  @mem_of_mem_nhds G τ.toTopSpace 1 U hU

@[to_additive]
private lemma conj_mem_nhds_one_local (τ : GroupTopologyLattice G) (g : G) {U : Set G}
    (hU : U ∈ τ.nhds 1) : (fun v ↦ g * v * g⁻¹) ⁻¹' U ∈ τ.nhds 1 := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [nhds_def] at hU ⊢
  exact (IsTopologicalGroup.continuous_conj g).continuousAt (by simpa using hU)

@[to_additive]
private lemma restrict_mono {σ τ : GroupTopologyLattice G} (N : Subgroup G) (h : σ ≤ τ) :
    σ.restrict N ≤ τ.restrict N := by
  rw [le_iff_nhds_one, restrict_nhds, restrict_nhds]
  exact Filter.comap_mono (le_iff_nhds_one.mp h)

@[to_additive]
private lemma quotient_mono {σ τ : GroupTopologyLattice G} (N : Subgroup G) [N.Normal]
    (h : σ ≤ τ) : σ.quotient N ≤ τ.quotient N :=
  (comapHom_mk'_le_iff N _ _).mp (((comapHom_mk'_le_iff N _ _).mpr le_rfl).trans h)

/-- For any central subgroup `N` of `G`, the lattice `GroupTopologyLattice N` of group topologies
on `N` is modular. -/
@[to_additive /-- For any central additive subgroup `N` of `G`, the lattice
`AddGroupTopologyLattice N` of additive group topologies on `N` is modular. -/]
instance instIsModularLatticeOfIsCentral (N : Subgroup G) [IsCentralSubgroup N] :
    IsModularLattice (GroupTopologyLattice N) := by
  let hc : CommGroup N :=
    { (inferInstance : Group N) with
      mul_comm := fun a b ↦ Subtype.ext (IsCentralSubgroup.comm_of_mem b.2 a.1) }
  exact @isModularLattice_of_commGroup N hc

/-- Taking the quotient by `N` distributes over joins with a topology pulled back from `G ⧸ N`:
`(σ ⊔ comapHom (QuotientGroup.mk' N) μ).quotient N = σ.quotient N ⊔ μ`. -/
@[to_additive (attr := simp, grind =)]
theorem quotient_sup_comapHom_mk' (σ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal]
    (μ : GroupTopologyLattice (G ⧸ N)) :
    (σ ⊔ comapHom (QuotientGroup.mk' N) μ).quotient N = σ.quotient N ⊔ μ := by
  have hle₂ : μ ≤ (σ ⊔ comapHom (QuotientGroup.mk' N) μ).quotient N :=
    (quotient_comapHom_mk' N μ).symm.le.trans (quotient_mono N le_sup_right)
  refine le_antisymm ?_ (sup_le (quotient_mono N le_sup_left) hle₂)
  rw [le_iff_nhds_one]
  intro S hS
  change S ∈ ((σ ⊔ comapHom (QuotientGroup.mk' N) μ).quotient N).nhds ((1 : G) : G ⧸ N) at hS
  rw [quotient_nhds_mk, Filter.mem_map, sup_nhds, comapHom_nhds, map_one, Filter.mem_inf_iff] at hS
  obtain ⟨A, hA, B', hB', hAB⟩ := hS
  rw [Filter.mem_comap] at hB'
  obtain ⟨B, hB, hB_sub⟩ := hB'
  have hpre : A ∩ (((↑) : G → G ⧸ N) ⁻¹' B) ⊆ ((↑) : G → G ⧸ N) ⁻¹' S :=
    (Set.inter_subset_inter_right A hB_sub).trans hAB.symm.subset
  have hsub : (((↑) : G → G ⧸ N) '' A) ∩ B ⊆ S := by
    rw [← Set.image_inter_preimage ((↑) : G → G ⧸ N) A B]
    exact (Set.image_mono hpre).trans (Set.image_preimage_subset _ S)
  have hA_quot : ((↑) : G → G ⧸ N) '' A ∈ (σ.quotient N).nhds 1 := by
    change ((↑) : G → G ⧸ N) '' A ∈ (σ.quotient N).nhds ((1 : G) : G ⧸ N)
    rw [quotient_nhds_mk]
    exact Filter.image_mem_map hA
  rw [sup_nhds]
  exact Filter.mem_of_superset (Filter.inter_mem_inf hA_quot hB) hsub

/-- Restricting a topology pulled back along `QuotientGroup.mk' N` to `N` yields the indiscrete
topology `⊥`. -/
@[to_additive (attr := simp, grind =)]
theorem restrict_comapHom_mk' (N : Subgroup G) [N.Normal] (μ : GroupTopologyLattice (G ⧸ N)) :
    (comapHom (QuotientGroup.mk' N) μ).restrict N = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [le_iff_isOpen]
  intro U hU
  rw [restrict_isOpen_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rw [comapHom_isOpen_iff] at hV
  obtain ⟨W, _, rfl⟩ := hV
  rw [isOpen_def, bot_toTopSpace, TopologicalSpace.isOpen_top_iff]
  by_cases h1 : (1 : G ⧸ N) ∈ W
  · right
    ext x
    have hx1 : ((x : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := QuotientGroup.eq.mpr (by simp [x.2])
    simpa [QuotientGroup.coe_mk', hx1] using h1
  · left
    ext x
    have hx1 : ((x : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := QuotientGroup.eq.mpr (by simp [x.2])
    simpa [QuotientGroup.coe_mk', hx1] using h1

@[to_additive]
private lemma restrict_eq_or_quotient_eq_of_wcovBy (N : Subgroup G) [N.Normal]
    {σ τ : GroupTopologyLattice G} (hw : σ ⩿ τ) :
    σ.restrict N = τ.restrict N ∨ σ.quotient N = τ.quotient N := by
  let μ := σ ⊔ comapHom (QuotientGroup.mk' N) (τ.quotient N)
  have hσμ : σ ≤ μ := le_sup_left
  have hμτ : μ ≤ τ := sup_le hw.le ((comapHom_mk'_le_iff N _ _).mpr le_rfl)
  rcases hw.eq_or_eq hσμ hμτ with h_eq | h_eq
  · right
    have hq := congrArg (fun α ↦ α.quotient N) h_eq
    rw [quotient_sup_comapHom_mk', sup_eq_right.mpr (quotient_mono N hw.le)] at hq
    exact hq.symm
  · left
    have hr := congrArg (fun α ↦ α.restrict N) h_eq
    rwa [restrict_sup, restrict_comapHom_mk', sup_bot_eq] at hr

end Helpers

section CoveringAndCentral

variable {G : Type*} [Group G]

/-- For any group `G` and normal subgroup `N` of `G`, if `σ ⋖ τ` in `GroupTopologyLattice G`, then
`σ.quotient N ⩿ τ.quotient N` in `GroupTopologyLattice (G ⧸ N)`. -/
@[to_additive /-- For any additive group `G` and normal additive subgroup `N` of `G`, if `σ ⋖ τ` in
`AddGroupTopologyLattice G`, then `σ.quotient N ⩿ τ.quotient N` in
`AddGroupTopologyLattice (G ⧸ N)`. -/]
theorem quotient_wcovBy_of_covBy (N : Subgroup G) [N.Normal] {σ τ : GroupTopologyLattice G}
    (h : σ ⋖ τ) : σ.quotient N ⩿ τ.quotient N := by
  refine ⟨quotient_mono N h.le, fun μ hσμ hμτ ↦ ?_⟩
  let μ' := comapHom (QuotientGroup.mk' N) μ
  have hμ'_le_τ : μ' ≤ τ := (comapHom_mk'_le_iff N μ τ).mpr hμτ.le
  rcases h.wcovBy.eq_or_eq (le_sup_left : σ ≤ σ ⊔ μ') (sup_le h.le hμ'_le_τ) with heq | heq
  · have hle : μ' ≤ σ := le_sup_right.trans heq.le
    exact hσμ.not_ge ((comapHom_mk'_le_iff N μ σ).mp hle)
  · have hq := congrArg (fun α ↦ α.quotient N) heq
    rw [quotient_sup_comapHom_mk', sup_eq_right.mpr hσμ.le] at hq
    exact hμτ.ne hq

/-- For any group `G` and central subgroup `N` of `G`, if `σ ⋖ τ` in `GroupTopologyLattice G`, then
`σ.restrict N ⩿ τ.restrict N` in `GroupTopologyLattice N`. -/
@[to_additive /-- For any additive group `G` and central additive subgroup `N` of `G`, if `σ ⋖ τ`
in `AddGroupTopologyLattice G`, then `σ.restrict N ⩿ τ.restrict N` in
`AddGroupTopologyLattice N`. -/]
theorem restrict_wcovBy_of_covBy (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (h : σ ⋖ τ) : σ.restrict N ⩿ τ.restrict N := by
  refine ⟨restrict_mono N h.le, fun ν hσν hντ ↦ ?_⟩
  let ℬ : Set (Set G) :=
    Set.image2 (fun (U : Set G) (W : Set N) ↦ U * ((↑) '' W))
      {U : Set G | U ∈ τ.nhds 1} {W : Set N | W ∈ ν.nhds 1}
  have h_ne : ℬ.Nonempty :=
    ⟨Set.univ * ((↑) '' (Set.univ : Set N)), Set.univ, univ_mem, Set.univ, univ_mem, rfl⟩
  have h_one : ∀ M ∈ ℬ, (1 : G) ∈ M := by
    rintro _ ⟨U, hU, W, hW, rfl⟩
    exact ⟨1, one_mem_of_mem_nhds_one τ hU, 1, ⟨1, one_mem_of_mem_nhds_one ν hW, rfl⟩, mul_one 1⟩
  have h_mul : ∀ M ∈ ℬ, ∃ M' ∈ ℬ, M' * M' ⊆ M := by
    rintro _ ⟨U, hU, W, hW, rfl⟩
    obtain ⟨U₁, hU₁, hU₁_mul⟩ := exists_nhds_one_mul_subset_local τ hU
    obtain ⟨W₁, hW₁, hW₁_mul⟩ := exists_nhds_one_mul_subset_local ν hW
    refine ⟨U₁ * ((↑) '' W₁), ⟨U₁, hU₁, W₁, hW₁, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u₁, hu₁, _, ⟨w₁, hw₁, rfl⟩, rfl⟩, _, ⟨u₂, hu₂, _, ⟨w₂, hw₂, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    have hcomm : (w₁ : G) * u₂ = u₂ * (w₁ : G) := (IsCentralSubgroup.comm_of_mem w₁.2 u₂).symm
    have hprod : (u₁ * (w₁ : G)) * (u₂ * (w₂ : G)) = (u₁ * u₂) * ((w₁ * w₂ : N) : G) := by
      simp [mul_assoc, ← mul_assoc (w₁ : G) u₂, hcomm]
    rw [hprod]
    exact mul_mem_mul (hU₁_mul (mul_mem_mul hu₁ hu₂)) ⟨w₁ * w₂, hW₁_mul (mul_mem_mul hw₁ hw₂), rfl⟩
  have h_inv : ∀ M ∈ ℬ, ∃ M' ∈ ℬ, M'⁻¹ ⊆ M := by
    rintro _ ⟨U, hU, W, hW, rfl⟩
    refine ⟨U⁻¹ * ((↑) '' W⁻¹), ⟨U⁻¹, inv_mem_nhds_one_local τ hU, W⁻¹,
      inv_mem_nhds_one_local ν hW, rfl⟩, fun y hy ↦ ?_⟩
    dsimp only
    obtain ⟨u, hu, _, ⟨w, hw, rfl⟩, hy_eq⟩ := Set.mem_inv.mp hy
    dsimp only at hy_eq
    have hcomm : u * (w : G) = (w : G) * u := IsCentralSubgroup.comm_of_mem w.2 u
    have hy_val : y = u⁻¹ * ((w⁻¹ : N) : G) := by
      rw [← inv_inv y, ← hy_eq, hcomm, mul_inv_rev, Subgroup.coe_inv]
    rw [hy_val]
    exact mul_mem_mul (Set.mem_inv.mp hu) ⟨w⁻¹, Set.mem_inv.mp hw, rfl⟩
  have h_conj : ∀ M ∈ ℬ, ∀ g : G, ∃ M' ∈ ℬ, (fun v ↦ g * v * g⁻¹) '' M' ⊆ M := by
    rintro _ ⟨U, hU, W, hW, rfl⟩ g
    let U₁ : Set G := (fun v ↦ g * v * g⁻¹) ⁻¹' U
    refine ⟨U₁ * ((↑) '' W), ⟨U₁, conj_mem_nhds_one_local τ g hU, W, hW, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, _, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    dsimp only
    have hgw : g * (w : G) * g⁻¹ = (w : G) := by
      rw [IsCentralSubgroup.comm_of_mem w.2 g, mul_assoc, mul_inv_cancel, mul_one]
    have hcalc : g * (u * (w : G)) * g⁻¹ = (g * u * g⁻¹) * (g * (w : G) * g⁻¹) := by
      simp [mul_assoc]
    rw [hcalc, hgw]
    exact mul_mem_mul hu ⟨w, hw, rfl⟩
  have h_inter : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, ∃ M₃ ∈ ℬ, M₃ ⊆ M₁ ∩ M₂ := by
    rintro _ ⟨U₁, hU₁, W₁, hW₁, rfl⟩ _ ⟨U₂, hU₂, W₂, hW₂, rfl⟩
    refine ⟨(U₁ ∩ U₂) * ((↑) '' (W₁ ∩ W₂)),
      ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, rfl⟩,
      subset_inter
        (mul_subset_mul inter_subset_left (Set.image_mono inter_subset_left))
        (mul_subset_mul inter_subset_right (Set.image_mono inter_subset_right))⟩
  obtain ⟨μ, hμ_bas⟩ :=
    (exists_hasBasis_nhds_one_iff h_ne h_one).mpr ⟨h_mul, h_inv, h_conj, h_inter⟩
  have hμ_le_τ : μ ≤ τ := le_iff_nhds_one.mpr fun S hS ↦ by
    obtain ⟨_, ⟨U, hU, W, hW, rfl⟩, hsub⟩ := hμ_bas.mem_iff.mp hS
    refine Filter.mem_of_superset hU fun u hu ↦ hsub ?_
    exact ⟨u, hu, 1, ⟨1, one_mem_of_mem_nhds_one ν hW, rfl⟩, mul_one u⟩
  have hμ_res : μ.restrict N = ν := by
    apply eq_iff_nhds_one.mpr
    apply le_antisymm
    · intro W hW
      obtain ⟨W₁, hW₁, hW₁_mul⟩ := exists_nhds_one_mul_subset_local ν hW
      have hW₁_τ : W₁ ∈ (τ.restrict N).nhds 1 := le_iff_nhds_one.mp hντ.le hW₁
      rw [restrict_nhds, Filter.mem_comap] at hW₁_τ ⊢
      obtain ⟨U₁, hU₁, hU₁_sub⟩ := hW₁_τ
      refine ⟨U₁ * ((↑) '' W₁), hμ_bas.mem_of_mem ⟨U₁, hU₁, W₁, hW₁, rfl⟩, fun n hn ↦ ?_⟩
      obtain ⟨u₁, hu₁, _, ⟨w₁, hw₁, rfl⟩, hn_eq⟩ := hn
      dsimp only at hn_eq
      have hu₁_eq : ((n * w₁⁻¹ : N) : G) = u₁ := by
        simp [Subgroup.coe_mul, ← hn_eq, mul_assoc]
      have hnw₁ : n * w₁⁻¹ ∈ W₁ := hU₁_sub (by simpa [hu₁_eq] using hu₁)
      simpa [mul_assoc] using hW₁_mul (mul_mem_mul hnw₁ hw₁)
    · intro T hT
      rw [restrict_nhds, Filter.mem_comap] at hT
      obtain ⟨S, hS, hS_sub⟩ := hT
      obtain ⟨_, ⟨U, hU, W, hW, rfl⟩, hUW_sub⟩ := hμ_bas.mem_iff.mp hS
      refine Filter.mem_of_superset hW fun w hw ↦ hS_sub (hUW_sub ?_)
      exact ⟨1, one_mem_of_mem_nhds_one τ hU, (w : G), ⟨w, hw, rfl⟩, one_mul (w : G)⟩
  rcases h.wcovBy.eq_or_eq (le_sup_left : σ ≤ σ ⊔ μ) (sup_le h.le hμ_le_τ) with heq | heq
  · have hμ_le_σ : μ ≤ σ := le_sup_right.trans heq.le
    exact hσν.not_ge (hμ_res ▸ restrict_mono N hμ_le_σ)
  · have hr := congrArg (fun α ↦ α.restrict N) heq
    rw [restrict_sup, hμ_res, sup_eq_right.mpr hσν.le] at hr
    exact hντ.ne hr

/-- Dichotomy for coverings modulo a central subgroup `N`: for `σ ≤ τ` in `GroupTopologyLattice G`,
`σ ⋖ τ` holds iff either `σ.restrict N = τ.restrict N` and `σ.quotient N ⋖ τ.quotient N`, or
`σ.restrict N ⋖ τ.restrict N` and `σ.quotient N = τ.quotient N`. -/
@[to_additive /-- Dichotomy for coverings modulo a central additive subgroup `N`: for `σ ≤ τ` in
`AddGroupTopologyLattice G`, `σ ⋖ τ` holds iff either `σ.restrict N = τ.restrict N` and
`σ.quotient N ⋖ τ.quotient N`, or `σ.restrict N ⋖ τ.restrict N` and
`σ.quotient N = τ.quotient N`. -/]
theorem covBy_iff_restrict_or_quotient (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (hle : σ ≤ τ) :
    σ ⋖ τ ↔ (σ.restrict N = τ.restrict N ∧ σ.quotient N ⋖ τ.quotient N) ∨
      (σ.restrict N ⋖ τ.restrict N ∧ σ.quotient N = τ.quotient N) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq := quotient_wcovBy_of_covBy N h
    have hr := restrict_wcovBy_of_covBy N h
    rcases restrict_eq_or_quotient_eq_of_wcovBy N h.wcovBy with hres | hquot
    · left
      refine ⟨hres, hq.covBy_of_ne fun hquot ↦ ?_⟩
      exact h.ne (eq_of_le_of_restrict_eq_of_quotient_eq hle hres hquot)
    · right
      refine ⟨hr.covBy_of_ne fun hres ↦ ?_, hquot⟩
      exact h.ne (eq_of_le_of_restrict_eq_of_quotient_eq hle hres hquot)
  · rcases h with ⟨hres, hquot⟩ | ⟨hres, hquot⟩
    · refine ⟨lt_of_le_of_ne hle fun heq ↦ hquot.ne (heq ▸ rfl), fun μ hσμ hμτ ↦ ?_⟩
      have hμ_res₁ : σ.restrict N = μ.restrict N :=
        le_antisymm (restrict_mono N hσμ.le) (hres ▸ restrict_mono N hμτ.le)
      have hμ_res₂ : μ.restrict N = τ.restrict N := hμ_res₁.symm.trans hres
      rcases hquot.wcovBy.eq_or_eq (quotient_mono N hσμ.le) (quotient_mono N hμτ.le) with hq | hq
      · exact hσμ.ne (eq_of_le_of_restrict_eq_of_quotient_eq hσμ.le hμ_res₁ hq.symm)
      · exact hμτ.ne (eq_of_le_of_restrict_eq_of_quotient_eq hμτ.le hμ_res₂ hq)
    · refine ⟨lt_of_le_of_ne hle fun heq ↦ hres.ne (heq ▸ rfl), fun μ hσμ hμτ ↦ ?_⟩
      have hμ_quot₁ : σ.quotient N = μ.quotient N :=
        le_antisymm (quotient_mono N hσμ.le) (hquot ▸ quotient_mono N hμτ.le)
      have hμ_quot₂ : μ.quotient N = τ.quotient N := hμ_quot₁.symm.trans hquot
      rcases hres.wcovBy.eq_or_eq (restrict_mono N hσμ.le) (restrict_mono N hμτ.le) with hr | hr
      · exact hσμ.ne (eq_of_le_of_restrict_eq_of_quotient_eq hσμ.le hr.symm hμ_quot₁)
      · exact hμτ.ne (eq_of_le_of_restrict_eq_of_quotient_eq hμτ.le hr hμ_quot₂)

/-- Weak-covering counterpart of `GroupTopologyLattice.covBy_iff_restrict_or_quotient`: for a
central subgroup `N` and `σ ≤ τ` in `GroupTopologyLattice G`, `σ ⩿ τ` holds iff either
`σ.restrict N = τ.restrict N` and `σ.quotient N ⩿ τ.quotient N`, or
`σ.restrict N ⩿ τ.restrict N` and `σ.quotient N = τ.quotient N`. -/
@[to_additive /-- Weak-covering counterpart of
`AddGroupTopologyLattice.covBy_iff_restrict_or_quotient`: for a central additive subgroup `N` and
`σ ≤ τ` in `AddGroupTopologyLattice G`, `σ ⩿ τ` holds iff either `σ.restrict N = τ.restrict N` and
`σ.quotient N ⩿ τ.quotient N`, or `σ.restrict N ⩿ τ.restrict N` and
`σ.quotient N = τ.quotient N`. -/]
theorem wcovBy_iff_restrict_or_quotient (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (hle : σ ≤ τ) :
    σ ⩿ τ ↔ (σ.restrict N = τ.restrict N ∧ σ.quotient N ⩿ τ.quotient N) ∨
      (σ.restrict N ⩿ τ.restrict N ∧ σ.quotient N = τ.quotient N) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨fun _ ↦ Or.inl ⟨rfl, WCovBy.refl _⟩, fun _ ↦ WCovBy.refl _⟩
  · refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
    · rcases (covBy_iff_restrict_or_quotient N hle).mp (hw.covBy_of_lt hlt) with
        ⟨hres, hquot⟩ | ⟨hres, hquot⟩
      · exact Or.inl ⟨hres, hquot.wcovBy⟩
      · exact Or.inr ⟨hres.wcovBy, hquot⟩
    · rcases h with ⟨hres, hquot⟩ | ⟨hres, hquot⟩
      · rcases eq_or_ne (σ.quotient N) (τ.quotient N) with hq_eq | hq_ne
        · exact (hlt.ne (eq_of_le_of_restrict_eq_of_quotient_eq hle hres hq_eq)).elim
        · exact ((covBy_iff_restrict_or_quotient N hle).mpr
            (Or.inl ⟨hres, hquot.covBy_of_ne hq_ne⟩)).wcovBy
      · rcases eq_or_ne (σ.restrict N) (τ.restrict N) with hr_eq | hr_ne
        · exact (hlt.ne (eq_of_le_of_restrict_eq_of_quotient_eq hle hr_eq hquot)).elim
        · exact ((covBy_iff_restrict_or_quotient N hle).mpr
            (Or.inr ⟨hres.covBy_of_ne hr_ne, hquot⟩)).wcovBy

end CoveringAndCentral

section InfBasisCentralQuotient

variable {G : Type*} [Group G]

@[to_additive]
private lemma exists_commute_swap_of_quotient_le (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (hq : σ.quotient N ≤ τ.quotient N) {U : Set G}
    (hU : U ∈ τ.nhds 1) {V : Set G} (hV : V ∈ σ.nhds 1) :
    ∃ U₀ ∈ τ.nhds 1, ∃ V₀ ∈ σ.nhds 1,
      U₀ ⊆ U ∧ V₀ ⊆ V ∧ V₀ * U₀ ⊆ U * V ∧ U₀ * V₀ ⊆ V * U ∧ (U₀ * V₀)⁻¹ ⊆ U * V := by
  obtain ⟨W, hW, hW_mul⟩ := exists_nhds_one_mul_subset_local σ hV
  obtain ⟨V₁, hV₁, hV₁_mul⟩ := exists_nhds_one_mul_subset_local σ hW
  have hV₁_one : (1 : G) ∈ V₁ := one_mem_of_mem_nhds_one σ hV₁
  have hV₁_triple : ∀ a ∈ V₁, ∀ b ∈ V₁, ∀ c ∈ V₁, a * b * c ∈ V := fun a ha b hb c hc ↦
    hW_mul (mul_mem_mul (hV₁_mul (mul_mem_mul ha hb)) (hV₁_mul ⟨c, hc, 1, hV₁_one, mul_one c⟩))
  let V₀ : Set G := V₁ ∩ V₁⁻¹
  have hV₀_mem : V₀ ∈ σ.nhds 1 := Filter.inter_mem hV₁ (inv_mem_nhds_one_local σ hV₁)
  have hV₀_sub : V₀ ⊆ V := fun v hv ↦ by
    simpa using hV₁_triple v hv.1 1 hV₁_one 1 hV₁_one
  have hπV₀_σ : ((↑) : G → G ⧸ N) '' V₀ ∈ (σ.quotient N).nhds 1 := by
    change ((↑) : G → G ⧸ N) '' V₀ ∈ (σ.quotient N).nhds ((1 : G) : G ⧸ N)
    rw [quotient_nhds_mk]
    exact Filter.image_mem_map hV₀_mem
  have hπV₀_τ : ((↑) : G → G ⧸ N) ⁻¹' (((↑) : G → G ⧸ N) '' V₀) ∈ τ.nhds 1 := by
    have hmem := le_iff_nhds_one.mp hq hπV₀_σ
    change ((↑) : G → G ⧸ N) '' V₀ ∈ (τ.quotient N).nhds ((1 : G) : G ⧸ N) at hmem
    rwa [quotient_nhds_mk, Filter.mem_map] at hmem
  let P : Set G := U ∩ (((↑) : G → G ⧸ N) ⁻¹' (((↑) : G → G ⧸ N) '' V₀))
  have hP_mem : P ∈ τ.nhds 1 := Filter.inter_mem hU hπV₀_τ
  let U₀ : Set G := P ∩ P⁻¹
  have hU₀_mem : U₀ ∈ τ.nhds 1 := Filter.inter_mem hP_mem (inv_mem_nhds_one_local τ hP_mem)
  have h_vu : ∀ u ∈ P, ∀ v ∈ V₀, v * u ∈ U * V := by
    rintro u ⟨huU, v', hv'V₀, hπeq⟩ v hvV₀
    obtain ⟨n, hnN, hu_eq⟩ : ∃ n ∈ N, u = v' * n :=
      ⟨(v')⁻¹ * u, QuotientGroup.eq.mp hπeq, (mul_inv_cancel_left v' u).symm⟩
    have hn_comm_v' : v' * n = n * v' := IsCentralSubgroup.comm_of_mem hnN v'
    have hn_comm_v : v * n = n * v := IsCentralSubgroup.comm_of_mem hnN v
    have hcalc : v * u = u * ((v')⁻¹ * v * v') := by
      calc v * u = v * (n * v') := by rw [hu_eq, hn_comm_v']
        _ = (v * n) * v' := by rw [mul_assoc]
        _ = (n * v) * v' := by rw [hn_comm_v]
        _ = (n * v') * ((v')⁻¹ * v * v') := by group
        _ = u * ((v')⁻¹ * v * v') := by rw [← hn_comm_v', ← hu_eq]
    rw [hcalc]
    have hv'_inv : (v')⁻¹ ∈ V₁ := Set.mem_inv.mp hv'V₀.2
    exact mul_mem_mul huU (hV₁_triple (v')⁻¹ hv'_inv v hvV₀.1 v' hv'V₀.1)
  have h_uv : ∀ u ∈ P, ∀ v ∈ V₀, u * v ∈ V * U := by
    rintro u ⟨huU, v', hv'V₀, hπeq⟩ v hvV₀
    obtain ⟨n, hnN, hu_eq⟩ : ∃ n ∈ N, u = v' * n :=
      ⟨(v')⁻¹ * u, QuotientGroup.eq.mp hπeq, (mul_inv_cancel_left v' u).symm⟩
    have hn_comm_v : n * v = v * n := (IsCentralSubgroup.comm_of_mem hnN v).symm
    have hcalc : u * v = (v' * v * (v')⁻¹) * u := by
      calc u * v = (v' * n) * v := by rw [hu_eq]
        _ = v' * (n * v) := by rw [mul_assoc]
        _ = v' * (v * n) := by rw [hn_comm_v]
        _ = (v' * v * (v')⁻¹) * (v' * n) := by group
        _ = (v' * v * (v')⁻¹) * u := by rw [← hu_eq]
    rw [hcalc]
    have hv'_inv : (v')⁻¹ ∈ V₁ := Set.mem_inv.mp hv'V₀.2
    exact mul_mem_mul (hV₁_triple v' hv'V₀.1 v hvV₀.1 (v')⁻¹ hv'_inv) huU
  refine ⟨U₀, hU₀_mem, V₀, hV₀_mem, fun u hu ↦ hu.1.1, hV₀_sub, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, u, hu, rfl⟩
    exact h_vu u hu.1 v hv
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact h_uv u hu.1 v hv
  · intro y hy
    obtain ⟨u, hu, v, hv, hy_eq⟩ := Set.mem_inv.mp hy
    have hy_val : y = v⁻¹ * u⁻¹ := by rw [← inv_inv y, ← hy_eq, mul_inv_rev]
    have hv_inv : v⁻¹ ∈ V₀ := ⟨Set.mem_inv.mp hv.2, by simpa using hv.1⟩
    have hu_inv : u⁻¹ ∈ P := Set.mem_inv.mp hu.2
    rw [hy_val]
    exact h_vu u⁻¹ hu_inv v⁻¹ hv_inv

/-- For a group `G` with a central subgroup `N`, if `σ.quotient N ≤ τ.quotient N` and `ℬ_τ`, `ℬ_σ`
are neighborhood bases of `1` in `τ` and `σ`, then `{U * V | U ∈ ℬ_τ, V ∈ ℬ_σ}` is a neighborhood
basis of `1` in `σ ⊓ τ`. -/
@[to_additive /-- For an additive group `G` with a central additive subgroup `N`, if
`σ.quotient N ≤ τ.quotient N` and `ℬ_τ`, `ℬ_σ` are neighborhood bases of `0` in `τ` and `σ`, then
`{U + V | U ∈ ℬ_τ, V ∈ ℬ_σ}` is a neighborhood basis of `0` in `σ ⊓ τ`. -/]
theorem hasBasis_inf_of_quotient_le (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (hq : σ.quotient N ≤ τ.quotient N)
    {ℬ_τ ℬ_σ : Set (Set G)} (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ_τ) id)
    (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ_σ) id) :
    ((σ ⊓ τ).nhds 1).HasBasis (· ∈ Set.image2 (· * ·) ℬ_τ ℬ_σ) id := by
  let ℬ : Set (Set G) := Set.image2 (· * ·) ℬ_τ ℬ_σ
  have hτ_one : ∀ U ∈ ℬ_τ, (1 : G) ∈ U := fun U hU ↦ one_mem_of_mem_nhds_one τ (hτ.mem_of_mem hU)
  have hσ_one : ∀ V ∈ ℬ_σ, (1 : G) ∈ V := fun V hV ↦ one_mem_of_mem_nhds_one σ (hσ.mem_of_mem hV)
  have hτ_ne : ℬ_τ.Nonempty := ⟨_, (hτ.mem_iff.mp univ_mem).choose_spec.1⟩
  have hσ_ne : ℬ_σ.Nonempty := ⟨_, (hσ.mem_iff.mp univ_mem).choose_spec.1⟩
  have h_ne : ℬ.Nonempty :=
    let ⟨U, hU⟩ := hτ_ne; let ⟨V, hV⟩ := hσ_ne; ⟨U * V, U, hU, V, hV, rfl⟩
  have h_one : ∀ W ∈ ℬ, (1 : G) ∈ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    exact ⟨1, hτ_one U hU, 1, hσ_one V hV, mul_one 1⟩
  obtain ⟨hτ_mul, _, hτ_conj, hτ_inter⟩ :=
    (exists_hasBasis_nhds_one_iff hτ_ne hτ_one).mp ⟨τ, hτ⟩
  obtain ⟨hσ_mul, _, hσ_conj, hσ_inter⟩ :=
    (exists_hasBasis_nhds_one_iff hσ_ne hσ_one).mp ⟨σ, hσ⟩
  have h_inv : ∀ W ∈ ℬ, ∃ W' ∈ ℬ, W'⁻¹ ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    obtain ⟨U₀, hU₀, V₀, hV₀, _, _, _, _, hinv⟩ :=
      exists_commute_swap_of_quotient_le N hq (hτ.mem_of_mem hU) (hσ.mem_of_mem hV)
    obtain ⟨U', hU', hU'_sub⟩ := hτ.mem_iff.mp hU₀
    obtain ⟨V', hV', hV'_sub⟩ := hσ.mem_iff.mp hV₀
    exact ⟨U' * V', ⟨U', hU', V', hV', rfl⟩,
      (Set.inv_subset_inv.mpr (mul_subset_mul hU'_sub hV'_sub)).trans hinv⟩
  have h_mul : ∀ W ∈ ℬ, ∃ W' ∈ ℬ, W' * W' ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩
    obtain ⟨U₁, hU₁, hU₁_mul⟩ := hτ_mul U hU
    obtain ⟨V₁, hV₁, hV₁_mul⟩ := hσ_mul V hV
    obtain ⟨U₀, hU₀, V₀, hV₀, hU₀_sub, hV₀_sub, hswap, _, _⟩ :=
      exists_commute_swap_of_quotient_le N hq (hτ.mem_of_mem hU₁) (hσ.mem_of_mem hV₁)
    obtain ⟨U₂, hU₂, hU₂_sub⟩ := hτ.mem_iff.mp hU₀
    obtain ⟨V₂, hV₂, hV₂_sub⟩ := hσ.mem_iff.mp hV₀
    refine ⟨U₂ * V₂, ⟨U₂, hU₂, V₂, hV₂, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, _, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩
    dsimp only
    have hvu : v₁ * u₂ ∈ U₁ * V₁ := hswap (mul_mem_mul (hV₂_sub hv₁) (hU₂_sub hu₂))
    obtain ⟨u₃, hu₃, v₃, hv₃, hvu_eq⟩ := hvu
    dsimp only at hvu_eq
    have hcalc : (u₁ * v₁) * (u₂ * v₂) = (u₁ * u₃) * (v₃ * v₂) := by
      calc (u₁ * v₁) * (u₂ * v₂) = u₁ * (v₁ * u₂) * v₂ := by group
        _ = u₁ * (u₃ * v₃) * v₂ := by rw [← hvu_eq]
        _ = (u₁ * u₃) * (v₃ * v₂) := by group
    rw [hcalc]
    exact mul_mem_mul (hU₁_mul (mul_mem_mul (hU₀_sub (hU₂_sub hu₁)) hu₃))
      (hV₁_mul (mul_mem_mul hv₃ (hV₀_sub (hV₂_sub hv₂))))
  have h_conj : ∀ W ∈ ℬ, ∀ x : G, ∃ W' ∈ ℬ, (fun v ↦ x * v * x⁻¹) '' W' ⊆ W := by
    rintro _ ⟨U, hU, V, hV, rfl⟩ x
    obtain ⟨U', hU', hU'_conj⟩ := hτ_conj U hU x
    obtain ⟨V', hV', hV'_conj⟩ := hσ_conj V hV x
    refine ⟨U' * V', ⟨U', hU', V', hV', rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    dsimp only
    have hcalc : x * (u * v) * x⁻¹ = (x * u * x⁻¹) * (x * v * x⁻¹) := by simp [mul_assoc]
    rw [hcalc]
    exact mul_mem_mul (hU'_conj ⟨u, hu, rfl⟩) (hV'_conj ⟨v, hv, rfl⟩)
  have h_inter : ∀ W₁ ∈ ℬ, ∀ W₂ ∈ ℬ, ∃ W₃ ∈ ℬ, W₃ ⊆ W₁ ∩ W₂ := by
    rintro _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, rfl⟩
    obtain ⟨U₃, hU₃, hU₃_sub⟩ := hτ_inter U₁ hU₁ U₂ hU₂
    obtain ⟨V₃, hV₃, hV₃_sub⟩ := hσ_inter V₁ hV₁ V₂ hV₂
    exact ⟨U₃ * V₃, ⟨U₃, hU₃, V₃, hV₃, rfl⟩, subset_inter
      (mul_subset_mul (hU₃_sub.trans inter_subset_left) (hV₃_sub.trans inter_subset_left))
      (mul_subset_mul (hU₃_sub.trans inter_subset_right) (hV₃_sub.trans inter_subset_right))⟩
  obtain ⟨μ, hμ_bas⟩ :=
    (exists_hasBasis_nhds_one_iff h_ne h_one).mpr ⟨h_mul, h_inv, h_conj, h_inter⟩
  have hμ_le_τ : μ ≤ τ := le_iff_nhds_one.mpr fun S hS ↦
    let ⟨_, ⟨U, hU, V, hV, hUV⟩, hsub⟩ := hμ_bas.mem_iff.mp hS
    Filter.mem_of_superset (hτ.mem_of_mem hU) fun u hu ↦
      hsub (hUV ▸ ⟨u, hu, 1, hσ_one V hV, mul_one u⟩)
  have hμ_le_σ : μ ≤ σ := le_iff_nhds_one.mpr fun S hS ↦
    let ⟨_, ⟨U, hU, V, hV, hUV⟩, hsub⟩ := hμ_bas.mem_iff.mp hS
    Filter.mem_of_superset (hσ.mem_of_mem hV) fun v hv ↦
      hsub (hUV ▸ ⟨1, hτ_one U hU, v, hv, one_mul v⟩)
  have hinf_le_μ : σ ⊓ τ ≤ μ := le_iff_nhds_one.mpr fun S hS ↦ by
    obtain ⟨M, hM, hMM⟩ := exists_nhds_one_mul_subset_local (σ ⊓ τ) hS
    obtain ⟨U, hU, hUM⟩ := hτ.mem_iff.mp (le_iff_nhds_one.mp inf_le_right hM)
    obtain ⟨V, hV, hVM⟩ := hσ.mem_iff.mp (le_iff_nhds_one.mp inf_le_left hM)
    exact hμ_bas.mem_iff.mpr ⟨U * V, ⟨U, hU, V, hV, rfl⟩, (mul_subset_mul hUM hVM).trans hMM⟩
  rwa [← le_antisymm (le_inf hμ_le_σ hμ_le_τ) hinf_le_μ]

/-- Reversed-product counterpart of `GroupTopologyLattice.hasBasis_inf_of_quotient_le`: under the
same hypotheses, `{V * U | V ∈ ℬ_σ, U ∈ ℬ_τ}` is also a neighborhood basis of `1` in `σ ⊓ τ`. -/
@[to_additive /-- Reversed-sum counterpart of
`AddGroupTopologyLattice.hasBasis_inf_of_quotient_le`: under the same hypotheses,
`{V + U | V ∈ ℬ_σ, U ∈ ℬ_τ}` is also a neighborhood basis of `0` in `σ ⊓ τ`. -/]
theorem hasBasis_inf_of_quotient_le_swap (N : Subgroup G) [IsCentralSubgroup N]
    {σ τ : GroupTopologyLattice G} (hq : σ.quotient N ≤ τ.quotient N)
    {ℬ_τ ℬ_σ : Set (Set G)} (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ_τ) id)
    (hσ : (σ.nhds 1).HasBasis (· ∈ ℬ_σ) id) :
    ((σ ⊓ τ).nhds 1).HasBasis (· ∈ Set.image2 (· * ·) ℬ_σ ℬ_τ) id := by
  have hbas := hasBasis_inf_of_quotient_le N hq hτ hσ
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨_, ⟨V, hV, U, hU, rfl⟩, hsub⟩ ↦ ?_⟩⟩
  · obtain ⟨_, ⟨U, hU, V, hV, rfl⟩, hsub⟩ := hbas.mem_iff.mp hS
    obtain ⟨U₀, hU₀, V₀, hV₀, _, _, hvu, _, _⟩ :=
      exists_commute_swap_of_quotient_le N hq (hτ.mem_of_mem hU) (hσ.mem_of_mem hV)
    obtain ⟨U', hU', hU'_sub⟩ := hτ.mem_iff.mp hU₀
    obtain ⟨V', hV', hV'_sub⟩ := hσ.mem_iff.mp hV₀
    exact ⟨V' * U', ⟨V', hV', U', hU', rfl⟩, (mul_subset_mul hV'_sub hU'_sub).trans
      (hvu.trans hsub)⟩
  · obtain ⟨U₀, hU₀, V₀, hV₀, _, _, _, huv, _⟩ :=
      exists_commute_swap_of_quotient_le N hq (hτ.mem_of_mem hU) (hσ.mem_of_mem hV)
    obtain ⟨U', hU', hU'_sub⟩ := hτ.mem_iff.mp hU₀
    obtain ⟨V', hV', hV'_sub⟩ := hσ.mem_iff.mp hV₀
    exact hbas.mem_iff.mpr ⟨U' * V', ⟨U', hU', V', hV', rfl⟩,
      (mul_subset_mul hU'_sub hV'_sub).trans (huv.trans hsub)⟩

end InfBasisCentralQuotient

section MulNormal

variable {G : Type*} [Group G]

/-- Coarse normal-coset topology `τ.mulNormal N` ($\tau^* \in \mathcal{L}_G$) pulled back from
`τ.quotient N` along `QuotientGroup.mk' N`, having identity neighborhood basis
`{U * N | 1 ∈ U ∧ τ.IsOpen U}`. -/
@[to_additive /-- Coarse normal-coset additive group topology `τ.addNormal N`
($\tau^* \in \mathcal{L}_G$) pulled back from `τ.quotient N` along `QuotientAddGroup.mk' N`, having
zero neighborhood basis `{U + N | 0 ∈ U ∧ τ.IsOpen U}`. -/]
def mulNormal (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    GroupTopologyLattice G :=
  comapHom (QuotientGroup.mk' N) (τ.quotient N)

@[to_additive]
lemma mulNormal_def (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    τ.mulNormal N = comapHom (QuotientGroup.mk' N) (τ.quotient N) := rfl

@[to_additive]
private lemma preimage_image_quotient_mk_eq_mul (N : Subgroup G) (U : Set G) :
    ((↑) : G → G ⧸ N) ⁻¹' (((↑) : G → G ⧸ N) '' U) = U * (N : Set G) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_mul, SetLike.mem_coe]
  refine ⟨fun ⟨u, hu, hπ⟩ ↦ ⟨u, hu, u⁻¹ * x, QuotientGroup.eq.mp hπ, mul_inv_cancel_left u x⟩,
    fun ⟨u, hu, n, hn, hux⟩ ↦ ⟨u, hu, QuotientGroup.eq.mpr ?_⟩⟩
  rw [← hux, inv_mul_cancel_left]
  exact hn

/-- If `ℬ` is a neighborhood basis of `1` in `τ`, then `{U * N | U ∈ ℬ}` is a neighborhood basis of
`1` in `τ.mulNormal N`. -/
@[to_additive /-- If `ℬ` is a neighborhood basis of `0` in `τ`, then `{U + N | U ∈ ℬ}` is a
neighborhood basis of `0` in `τ.addNormal N`. -/]
theorem hasBasis_mulNormal_of_hasBasis {τ : GroupTopologyLattice G} (N : Subgroup G) [N.Normal]
    {ℬ : Set (Set G)} (hτ : (τ.nhds 1).HasBasis (· ∈ ℬ) id) :
    ((τ.mulNormal N).nhds 1).HasBasis (· ∈ (· * (N : Set G)) '' ℬ) id := by
  rw [mulNormal_def, comapHom_nhds]
  change (Filter.comap ((↑) : G → G ⧸ N) ((τ.quotient N).nhds ((1 : G) : G ⧸ N))).HasBasis _ _
  rw [quotient_nhds_mk]
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨_, ⟨U, hU, rfl⟩, hsub⟩ ↦ ?_⟩⟩
  · rw [Filter.mem_comap] at hS
    obtain ⟨V, hV, hV_sub⟩ := hS
    obtain ⟨U, hU, hU_sub⟩ := (hτ.map ((↑) : G → G ⧸ N)).mem_iff.mp hV
    refine ⟨U * (N : Set G), ⟨U, hU, rfl⟩, ?_⟩
    rw [← preimage_image_quotient_mk_eq_mul]
    exact (Set.preimage_mono hU_sub).trans hV_sub
  · rw [Filter.mem_comap]
    refine ⟨((↑) : G → G ⧸ N) '' U, Filter.image_mem_map (hτ.mem_of_mem hU), ?_⟩
    rwa [preimage_image_quotient_mk_eq_mul]

/-- The neighborhood filter of `1` in `τ.mulNormal N` has basis
`{U * N | (1 : G) ∈ U ∧ τ.IsOpen U}`. -/
@[to_additive /-- The neighborhood filter of `0` in `τ.addNormal N` has basis
`{U + N | (0 : G) ∈ U ∧ τ.IsOpen U}`. -/]
theorem hasBasis_mulNormal (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    ((τ.mulNormal N).nhds 1).HasBasis
      (· ∈ (· * (N : Set G)) '' {U : Set G | (1 : G) ∈ U ∧ τ.IsOpen U}) id := by
  apply hasBasis_mulNormal_of_hasBasis N
  rw [nhds_def]
  exact @nhds_basis_opens G τ.toTopSpace 1

/-- Restricting `τ.mulNormal N` to `N` yields the indiscrete topology `⊥`. -/
@[to_additive (attr := simp, grind =)]
theorem restrict_mulNormal (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    (τ.mulNormal N).restrict N = ⊥ :=
  restrict_comapHom_mk' N (τ.quotient N)

/-- The coarse normal-coset topology `τ.mulNormal N` is coarser than or equal to `τ`. -/
@[to_additive /-- The coarse normal-coset additive topology `τ.addNormal N` is coarser than or equal
to `τ`. -/]
theorem mulNormal_le (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    τ.mulNormal N ≤ τ :=
  (comapHom_mk'_le_iff N (τ.quotient N) τ).mpr le_rfl

/-- Taking the quotient of `τ.mulNormal N` by `N` recovers `τ.quotient N`. -/
@[to_additive (attr := simp, grind =)]
theorem quotient_mulNormal (τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    (τ.mulNormal N).quotient N = τ.quotient N :=
  quotient_comapHom_mk' N (τ.quotient N)

/-- For any normal subgroup `N` and group topologies `σ, τ` on `G`,
`(σ ⊔ τ.mulNormal N).quotient N = σ.quotient N ⊔ τ.quotient N`. -/
@[to_additive (attr := simp, grind =)]
theorem quotient_sup_mulNormal (σ τ : GroupTopologyLattice G) (N : Subgroup G) [N.Normal] :
    (σ ⊔ τ.mulNormal N).quotient N = σ.quotient N ⊔ τ.quotient N := by
  rw [mulNormal_def, quotient_sup_comapHom_mk']

end MulNormal

section SemiModular

variable {G : Type*} [Group G]

/-- Order (and hence lattice) isomorphism between the closed interval
`Set.Icc ⊥ (comapHom (QuotientGroup.mk' N) ⊤)` in `GroupTopologyLattice G` and
`GroupTopologyLattice (G ⧸ N)`, sending `⟨τ, _⟩` to `τ.quotient N`. -/
@[to_additive /-- Order (and hence lattice) isomorphism between the closed interval
`Set.Icc ⊥ (comapHom (QuotientAddGroup.mk' N) ⊤)` in `AddGroupTopologyLattice G` and
`AddGroupTopologyLattice (G ⧸ N)`, sending `⟨τ, _⟩` to `τ.quotient N`. -/]
def quotientIntervalOrderIso (N : Subgroup G) [N.Normal] :
    Set.Icc (⊥ : GroupTopologyLattice G) (comapHom (QuotientGroup.mk' N) ⊤) ≃o
      GroupTopologyLattice (G ⧸ N) where
  toFun τ := (τ : GroupTopologyLattice G).quotient N
  invFun μ := ⟨comapHom (QuotientGroup.mk' N) μ, bot_le,
    (comapHom_mk'_le_iff N μ (comapHom (QuotientGroup.mk' N) ⊤)).mpr
      (by rw [quotient_comapHom_mk']; exact le_top)⟩
  left_inv := by
    rintro ⟨τ, _, hτ_le⟩
    ext1
    change τ.mulNormal N = τ
    refine eq_of_le_of_restrict_eq_of_quotient_eq (mulNormal_le τ N) ?_ (quotient_mulNormal τ N)
    rw [restrict_mulNormal]
    exact (le_antisymm ((restrict_mono N hτ_le).trans (restrict_comapHom_mk' N ⊤).le) bot_le).symm
  right_inv μ := quotient_comapHom_mk' N μ
  map_rel_iff' := by
    rintro ⟨τ₁, h₁_bot, h₁_top⟩ ⟨τ₂, h₂_bot, h₂_top⟩
    refine ⟨fun h ↦ ?_, fun h ↦ quotient_mono N h⟩
    have h₁_eq : τ₁.mulNormal N = τ₁ :=
      eq_of_le_of_restrict_eq_of_quotient_eq (mulNormal_le τ₁ N)
        ((restrict_mulNormal τ₁ N).trans
          (le_antisymm ((restrict_mono N h₁_top).trans (restrict_comapHom_mk' N ⊤).le) bot_le).symm)
        (quotient_mulNormal τ₁ N)
    have h₂_eq : τ₂.mulNormal N = τ₂ :=
      eq_of_le_of_restrict_eq_of_quotient_eq (mulNormal_le τ₂ N)
        ((restrict_mulNormal τ₂ N).trans
          (le_antisymm ((restrict_mono N h₂_top).trans (restrict_comapHom_mk' N ⊤).le) bot_le).symm)
        (quotient_mulNormal τ₂ N)
    change τ₁ ≤ τ₂
    rw [← h₁_eq, ← h₂_eq, mulNormal_def, mulNormal_def, comapHom_mk'_le_iff, quotient_comapHom_mk']
    exact h

@[to_additive]
lemma quotientIntervalOrderIso_def (N : Subgroup G) [N.Normal]
    (τ : Set.Icc (⊥ : GroupTopologyLattice G) (comapHom (QuotientGroup.mk' N) ⊤)) :
    quotientIntervalOrderIso N τ = (τ : GroupTopologyLattice G).quotient N := rfl

@[to_additive (attr := simp, grind =)]
lemma quotientIntervalOrderIso_apply (N : Subgroup G) [N.Normal]
    (τ : Set.Icc (⊥ : GroupTopologyLattice G) (comapHom (QuotientGroup.mk' N) ⊤)) :
    quotientIntervalOrderIso N τ = (τ : GroupTopologyLattice G).quotient N := rfl

@[to_additive (attr := simp, grind =)]
lemma coe_quotientIntervalOrderIso_symm_apply (N : Subgroup G) [N.Normal]
    (μ : GroupTopologyLattice (G ⧸ N)) :
    ((quotientIntervalOrderIso N).symm μ : GroupTopologyLattice G) =
      comapHom (QuotientGroup.mk' N) μ := rfl

private lemma isUpperModularLattice_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) [IsUpperModularLattice L₁] : IsUpperModularLattice L₂ := by
  rw [Order.isUpperModularLattice_iff_wcovBy_sup]
  intro a b c hba
  have hba' : e.symm b ⋖ e.symm a :=
    ⟨e.symm.lt_iff_lt.mpr hba.lt, fun z hbz hza ↦ hba.2
      (by simpa using e.lt_iff_lt.mpr hbz) (by simpa using e.lt_iff_lt.mpr hza)⟩
  have hw' : e.symm b ⊔ e.symm c ⩿ e.symm a ⊔ e.symm c :=
    (Order.isUpperModularLattice_iff_wcovBy_sup L₁).mp inferInstance (e.symm c) hba'
  refine ⟨sup_le_sup_right hba.le c, fun z hbz hza ↦ ?_⟩
  have h1 : e.symm (b ⊔ c) < e.symm z := e.symm.lt_iff_lt.mpr hbz
  have h2 : e.symm z < e.symm (a ⊔ c) := e.symm.lt_iff_lt.mpr hza
  rw [e.symm.map_sup] at h1 h2
  exact hw'.2 h1 h2

/-- For any group `G` and central subgroup `N` of `G`, `GroupTopologyLattice G` is upper modular
(semi-modular) if and only if `GroupTopologyLattice (G ⧸ N)` is upper modular. -/
@[to_additive /-- For any additive group `G` and central additive subgroup `N` of `G`,
`AddGroupTopologyLattice G` is upper modular (semi-modular) if and only if
`AddGroupTopologyLattice (G ⧸ N)` is upper modular. -/]
theorem isUpperModularLattice_iff_quotient (N : Subgroup G) [IsCentralSubgroup N] :
    IsUpperModularLattice (GroupTopologyLattice G) ↔
      IsUpperModularLattice (GroupTopologyLattice (G ⧸ N)) := by
  refine ⟨fun hG ↦ ?_, fun hQN ↦ ?_⟩
  · have _ : IsUpperModularLattice
        (Set.Icc (⊥ : GroupTopologyLattice G) (comapHom (QuotientGroup.mk' N) ⊤)) :=
      Set.Icc.isUpperModularLattice
    exact isUpperModularLattice_of_orderIso (quotientIntervalOrderIso N)
  rw [Order.isUpperModularLattice_iff_wcovBy_sup]
  intro τ₂ τ₁ σ₀ hcov
  let σ := τ₁ ⊔ σ₀
  have hτ₁_le_σ : τ₁ ≤ σ := le_sup_left
  have hsup₁ : τ₁ ⊔ σ₀ = σ := rfl
  have hsup₂ : τ₂ ⊔ σ₀ = τ₂ ⊔ σ := by
    rw [← sup_assoc, sup_eq_left.mpr hcov.le]
  rw [hsup₁, hsup₂]
  let τ₁' := τ₁ ⊔ σ.mulNormal N
  let τ₂' := τ₂ ⊔ σ.mulNormal N
  have hτ₁'_le_σ : τ₁' ≤ σ := sup_le hτ₁_le_σ (mulNormal_le σ N)
  have he1 : τ₂' ⊔ σ = τ₂ ⊔ σ := by
    dsimp only [τ₂']
    rw [sup_assoc, sup_eq_right.mpr (mulNormal_le σ N)]
  have hτ₁'_le_τ₂' : τ₁' ≤ τ₂' := sup_le_sup_right hcov.le (σ.mulNormal N)
  have he2_1 : τ₁'.quotient N = τ₁.quotient N ⊔ σ.quotient N := quotient_sup_mulNormal τ₁ σ N
  have he2_2 : τ₂'.quotient N = τ₂.quotient N ⊔ σ.quotient N := quotient_sup_mulNormal τ₂ σ N
  have he3 : τ₁'.quotient N = σ.quotient N :=
    he2_1.trans (sup_eq_right.mpr (quotient_mono N hτ₁_le_σ))
  have hres₁' : τ₁'.restrict N = τ₁.restrict N := by
    dsimp only [τ₁']
    rw [restrict_sup, restrict_mulNormal, sup_bot_eq]
  have hres₂' : τ₂'.restrict N = τ₂.restrict N := by
    dsimp only [τ₂']
    rw [restrict_sup, restrict_mulNormal, sup_bot_eq]
  have hclaim : τ₁' ⩿ τ₂' := by
    rcases (covBy_iff_restrict_or_quotient N hcov.le).mp hcov with ⟨hres, hquot⟩ | ⟨hres, hquot⟩
    · apply (wcovBy_iff_restrict_or_quotient N hτ₁'_le_τ₂').mpr
      left
      refine ⟨hres₁'.trans (hres.trans hres₂'.symm), ?_⟩
      rw [he2_1, he2_2]
      exact (Order.isUpperModularLattice_iff_wcovBy_sup _).mp hQN (σ.quotient N) hquot
    · apply (wcovBy_iff_restrict_or_quotient N hτ₁'_le_τ₂').mpr
      right
      refine ⟨?_, by rw [he2_1, he2_2, hquot]⟩
      rw [hres₁', hres₂']
      exact hres.wcovBy
  rcases eq_or_ne τ₁' τ₂' with h_eq | h_ne
  · rw [← he1, ← h_eq, sup_eq_right.mpr hτ₁'_le_σ]
    exact WCovBy.refl σ
  · have hcov' : τ₁' ⋖ τ₂' := hclaim.covBy_of_ne h_ne
    rcases (covBy_iff_restrict_or_quotient N hcov'.le).mp hcov' with
      ⟨hres', hquot'⟩ | ⟨hres', hquot'⟩
    · have hjoin_eq : τ₁' ⊔ τ₂'.mulNormal N = τ₂' := by
        refine eq_of_le_of_restrict_eq_of_quotient_eq (N := N)
          (sup_le hcov'.le (mulNormal_le τ₂' N)) ?_ ?_
        · rw [restrict_sup, restrict_mulNormal, sup_bot_eq, hres']
        · rw [quotient_sup_mulNormal, sup_eq_right.mpr hquot'.le]
      have hjoin_σ : τ₂' ⊔ σ = σ ⊔ τ₂'.mulNormal N := by
        calc τ₂' ⊔ σ = (τ₁' ⊔ τ₂'.mulNormal N) ⊔ σ := by rw [hjoin_eq]
          _ = τ₂'.mulNormal N ⊔ (τ₁' ⊔ σ) := by ac_rfl
          _ = σ ⊔ τ₂'.mulNormal N := by rw [sup_eq_right.mpr hτ₁'_le_σ, sup_comm]
      have hq_join : (τ₂' ⊔ σ).quotient N = τ₂'.quotient N := by
        rw [hjoin_σ, quotient_sup_mulNormal, ← he3, sup_eq_right.mpr hquot'.le]
      have hr_join : σ.restrict N = (τ₂' ⊔ σ).restrict N := by
        symm
        calc (τ₂' ⊔ σ).restrict N = τ₂'.restrict N ⊔ σ.restrict N := restrict_sup τ₂' σ N
          _ = τ₁'.restrict N ⊔ σ.restrict N := by rw [← hres']
          _ = (τ₁' ⊔ σ).restrict N := (restrict_sup τ₁' σ N).symm
          _ = σ.restrict N := by rw [sup_eq_right.mpr hτ₁'_le_σ]
      have hcov_σ : σ ⋖ τ₂' ⊔ σ := (covBy_iff_restrict_or_quotient N le_sup_right).mpr
        (Or.inl ⟨hr_join, by rwa [hq_join, ← he3]⟩)
      rw [← he1]
      exact hcov_σ.wcovBy
    · by_cases hτ₂'_σ : τ₂' ≤ σ
      · rw [← he1, sup_eq_right.mpr hτ₂'_σ]
        exact WCovBy.refl σ
      · rw [← he1, sup_comm]
        have hlt_σ : σ < σ ⊔ τ₂' :=
          lt_of_le_of_ne le_sup_left fun h_eq ↦ hτ₂'_σ (le_sup_right.trans h_eq.symm.le)
        refine (CovBy.wcovBy ⟨hlt_σ, fun μ hσμ hμ_lt ↦ ?_⟩)
        have hq_τ₂'_μ : τ₂'.quotient N ≤ μ.quotient N := by
          rw [← hquot', he3]
          exact quotient_mono N hσμ.le
        have h_not_le : ¬ τ₂' ≤ μ := fun hle ↦ hμ_lt.not_ge (sup_le hσμ.le hle)
        have hinf_lt : μ ⊓ τ₂' < τ₂' :=
          lt_of_le_of_ne inf_le_right fun h_eq ↦ h_not_le (h_eq ▸ inf_le_left)
        have hinf_eq : μ ⊓ τ₂' = τ₁' :=
          (hcov'.wcovBy.eq_or_eq
            (le_inf (hτ₁'_le_σ.trans hσμ.le) hcov'.le) inf_le_right).resolve_right hinf_lt.ne
        have hinf_le_σ : τ₂' ⊓ μ ≤ σ := by
          rw [inf_comm, hinf_eq]
          exact hτ₁'_le_σ
        have hbas_inf := hasBasis_inf_of_quotient_le_swap N hq_τ₂'_μ
          (μ.nhds 1).basis_sets (τ₂'.nhds 1).basis_sets
        have hμ_le_σ : μ ≤ σ := le_iff_nhds_one.mpr fun V hV ↦ by
          obtain ⟨V₁, hV₁, hV₁_mul⟩ := exists_nhds_one_mul_subset_local μ hV
          have hV₁_join : V₁ ∈ (σ ⊔ τ₂').nhds 1 := le_iff_nhds_one.mp hμ_lt.le hV₁
          rw [sup_nhds, Filter.mem_inf_iff] at hV₁_join
          obtain ⟨U₁, hU₁, W, hW, hUW_eq⟩ := hV₁_join
          obtain ⟨U₂, hU₂, hU₂_mul⟩ := exists_nhds_one_mul_subset_local σ hU₁
          have hU₂_inv_μ : U₂⁻¹ ∈ μ.nhds 1 :=
            le_iff_nhds_one.mp hσμ.le (inv_mem_nhds_one_local σ hU₂)
          let V₂ : Set G := V₁ ∩ U₂⁻¹
          have hV₂ : V₂ ∈ μ.nhds 1 := Filter.inter_mem hV₁ hU₂_inv_μ
          have hWV₂_inf : W * V₂ ∈ (τ₂' ⊓ μ).nhds 1 :=
            hbas_inf.mem_of_mem ⟨W, hW, V₂, hV₂, rfl⟩
          have hWV₂_σ : W * V₂ ∈ σ.nhds 1 := le_iff_nhds_one.mp hinf_le_σ hWV₂_inf
          refine Filter.mem_of_superset (Filter.inter_mem hU₂ hWV₂_σ) ?_
          rintro u ⟨huU₂, w, hwW, v, hvV₂, rfl⟩
          have hv_inv : v⁻¹ ∈ U₂ := Set.mem_inv.mp hvV₂.2
          have hwU₁ : w ∈ U₁ := by
            have hprod : (w * v) * v⁻¹ ∈ U₂ * U₂ := mul_mem_mul huU₂ hv_inv
            rw [mul_inv_cancel_right] at hprod
            exact hU₂_mul hprod
          exact hV₁_mul (mul_mem_mul (hUW_eq ▸ ⟨hwU₁, hwW⟩) hvV₂.1)
        exact hσμ.not_ge hμ_le_σ

end SemiModular

section Nilpotent

/-- For any nilpotent group `G`, the lattice `GroupTopologyLattice G` of group topologies on `G`
is upper modular (semi-modular). -/
@[to_additive
/-- For any nilpotent additive group `G`, the lattice `AddGroupTopologyLattice G` of additive group
topologies on `G` is upper modular (semi-modular). -/]
instance instIsUpperModularLatticeOfIsNilpotent {G : Type*} [Group G] [Group.IsNilpotent G] :
    IsUpperModularLattice (GroupTopologyLattice G) := by
  apply @Group.nilpotent_center_quotient_ind
    (fun H _ _ ↦ IsUpperModularLattice (GroupTopologyLattice H)) G _ _
  · intro H _ _
    refine ⟨fun {a b} hcov ↦ (hcov.ne (eq_iff_nhds_one.mpr ?_)).elim⟩
    ext U
    refine ⟨fun hU ↦ Filter.mem_of_superset univ_mem fun x _ ↦ ?_,
      fun hU ↦ Filter.mem_of_superset univ_mem fun x _ ↦ ?_⟩
    · rw [Subsingleton.elim x 1]
      exact one_mem_of_mem_nhds_one (a ⊓ b) hU
    · rw [Subsingleton.elim x 1]
      exact one_mem_of_mem_nhds_one a hU
  · intro H _ _ ih
    exact (isUpperModularLattice_iff_quotient (Subgroup.center H)).mpr ih

/-- For any nilpotent group `G`, `GroupTopologyLattice G` satisfies the Jordan–Hölder chain
condition. -/
@[to_additive /-- For any nilpotent additive group `G`, `AddGroupTopologyLattice G` satisfies the
Jordan–Hölder chain condition. -/]
theorem hasJordanHolderChainCondition_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    Order.HasJordanHolderChainCondition (GroupTopologyLattice G) :=
  Order.hasJordanHolderChainCondition_of_isUpperModularLattice (GroupTopologyLattice G)

/-- For any nilpotent group `G` and any endpoints `a, b : GroupTopologyLattice G`, if `C₁` and `C₂`
are non-refinable chains between `a` and `b` and `C₁` is finite, then `C₂` is also finite and
`C₁.ncard = C₂.ncard`. -/
@[to_additive /-- For any nilpotent additive group `G` and any endpoints
`a, b : AddGroupTopologyLattice G`, if `C₁` and `C₂` are non-refinable chains between `a` and `b`
and `C₁` is finite, then `C₂` is also finite and `C₁.ncard = C₂.ncard`. -/]
theorem finite_and_ncard_eq_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    {a b : GroupTopologyLattice G} {C₁ C₂ : Set (GroupTopologyLattice G)}
    (hC₁ : Order.IsNonRefinableChainBetween a b C₁)
    (hC₂ : Order.IsNonRefinableChainBetween a b C₂) (hfin : C₁.Finite) :
    C₂.Finite ∧ C₁.ncard = C₂.ncard :=
  (hasJordanHolderChainCondition_of_isNilpotent G).finite_and_ncard_eq_of_finite hC₁ hC₂ hfin

/-- Concrete non-abelian nilpotent benchmark on the dihedral group `DihedralGroup 4` of order `8`:
`DihedralGroup 4` is nilpotent and non-commutative, its center is a nontrivial central subgroup,
and `GroupTopologyLattice (DihedralGroup 4)` is upper modular. -/
theorem isUpperModularLattice_dihedralGroup_four :
    Group.IsNilpotent (DihedralGroup 4) ∧
      IsCentralSubgroup (Subgroup.center (DihedralGroup 4)) ∧
      Subgroup.center (DihedralGroup 4) ≠ ⊥ ∧
      ¬ IsMulCommutative (DihedralGroup 4) ∧
      IsUpperModularLattice (GroupTopologyLattice (DihedralGroup 4)) := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnil : Group.IsNilpotent (DihedralGroup 4) :=
    (IsPGroup.of_card (p := 2) (n := 3) (DihedralGroup.nat_card (n := 4))).isNilpotent
  exact ⟨hnil, inferInstance, Group.IsNilpotent.center_ne_bot (DihedralGroup 4),
    DihedralGroup.not_commutative (by decide) (by decide), inferInstance⟩

end Nilpotent

end GroupTopologyLattice

end Papers.arxiv_2310_08269
