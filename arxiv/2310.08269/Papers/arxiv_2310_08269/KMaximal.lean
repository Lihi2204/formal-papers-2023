module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.BohrSequential
public import PaperLib.Topology.Algebra.Group.BohrTopology
public import Papers.arxiv_2310_08269.Preliminaries

/-!
# $k$-Maximal Group Topologies, Property $P_k$, Property Q, and Inductive Characterization

This module formalizes $k$-maximal Hausdorff group topologies $\mathcal{A}_k(G)$, Property $P_k$,
Zorn's lemma existence of $1$-maximal topologies, Property Q, and the inductive characterization of
$P_{k+1}$ from Section 1 (lines 162–165) and Section 3 (lines 655–681) of Dekui Peng,
*"On The Lattice of Group Topologies"* (`arXiv:2310.08269`).

## Main declarations

- `GroupTopologyLattice.IsKMaximal`, `AddGroupTopologyLattice.IsKMaximal`,
  `GroupTopologyLattice.isKMaximal_zero_iff`, `GroupTopologyLattice.isKMaximal_one_iff`,
  `GroupTopologyLattice.isAntichain_setOf_isKMaximal`,
  `GroupTopologyLattice.exists_isKMaximal_one_of_lt_top`,
  `AddGroupTopologyLattice.exists_isKMaximal_one_of_infinite`: $k$-maximal Hausdorff group
  topologies, antichain property, and Zorn existence of maximal group topologies.
- `Group.HasPropertyP`, `AddGroup.HasPropertyP`,
  `Group.isMaxChain_hausdorff_iff_isNonRefinableChain`: Property $P_k$ and maximal Hausdorff
  chain characterization.
- `GroupTopologyLattice.HasPropertyQ`, `AddGroupTopologyLattice.HasPropertyQ`,
  `AddGroup.HasPropertyP.of_succ`, `AddGroup.hasPropertyP_succ_iff`,
  `AddGroup.hasPropertyP_one_iff`: Property Q and the inductive characterization of $P_{k+1}$
  (`\label{le0}`).

## Source correspondence

In `lattice.tex`:

- $k$-maximal topologies $\mathcal{A}_k(G)$ and antichain property (Section 1, lines 162–163):
  `GroupTopologyLattice.IsKMaximal`, `AddGroupTopologyLattice.IsKMaximal`,
  `GroupTopologyLattice.isKMaximal_zero_iff`, `GroupTopologyLattice.isKMaximal_one_iff`,
  `GroupTopologyLattice.isAntichain_setOf_isKMaximal`.
- Property $P_k$ and Zorn existence for $P_1$ (Section 1, lines 164–165):
  `Group.HasPropertyP`, `AddGroup.HasPropertyP`,
  `Group.isMaxChain_hausdorff_iff_isNonRefinableChain`,
  `GroupTopologyLattice.exists_isKMaximal_one_of_lt_top`,
  `AddGroupTopologyLattice.exists_isKMaximal_one_of_infinite`.
- Property Q (Section 3, lines 660–662): `GroupTopologyLattice.HasPropertyQ`,
  `AddGroupTopologyLattice.HasPropertyQ`.
- Lemma `\label{le0}` (Section 3, lines 666–681): `AddGroup.HasPropertyP.of_succ`,
  `AddGroup.hasPropertyP_succ_iff`, `AddGroup.hasPropertyP_one_iff`.
-/

@[expose] public section

noncomputable section

open Cardinal Filter Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2310_08269

/-! ### Chain Helpers and $k$-Maximal Group Topologies -/

namespace Order

lemma isNonRefinableChainBetween_union {P : Type*} [PartialOrder P] {a b c : P}
    {C₁ C₂ : Set P} (hC₁ : IsNonRefinableChainBetween a b C₁)
    (hC₂ : IsNonRefinableChainBetween b c C₂) :
    IsNonRefinableChainBetween a c (C₁ ∪ C₂) := by
  obtain ⟨h₁_chain, h₁_sub, h₁_max⟩ := (isNonRefinableChainBetween_iff_maximal_Icc hC₁.le).mp hC₁
  obtain ⟨h₂_chain, h₂_sub, h₂_max⟩ := (isNonRefinableChainBetween_iff_maximal_Icc hC₂.le).mp hC₂
  refine (isNonRefinableChainBetween_iff_maximal_Icc (hC₁.le.trans hC₂.le)).mpr
    ⟨?_, ?_, fun D hD hDIcc hsub ↦ ?_⟩
  · rintro x (hx | hx) y (hy | hy) -
    · exact h₁_chain.total hx hy
    · exact Or.inl ((h₁_sub hx).2.trans (h₂_sub hy).1)
    · exact Or.inr ((h₁_sub hy).2.trans (h₂_sub hx).1)
    · exact h₂_chain.total hx hy
  · rintro x (hx | hx)
    · exact ⟨(h₁_sub hx).1, (h₁_sub hx).2.trans hC₂.le⟩
    · exact ⟨hC₁.le.trans (h₂_sub hx).1, (h₂_sub hx).2⟩
  · have hD₁ : {x ∈ D | x ≤ b} = C₁ := h₁_max _ (hD.mono fun _ hx ↦ hx.1)
      (fun x hx ↦ ⟨(hDIcc hx.1).1, hx.2⟩) (fun x hx ↦ ⟨hsub (Or.inl hx), (h₁_sub hx).2⟩)
    have hD₂ : {x ∈ D | b ≤ x} = C₂ := h₂_max _ (hD.mono fun _ hx ↦ hx.1)
      (fun x hx ↦ ⟨hx.2, (hDIcc hx.1).2⟩) (fun x hx ↦ ⟨hsub (Or.inr hx), (h₂_sub hx).1⟩)
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hsub hx⟩
    rcases hD.total hx (hsub (Or.inl hC₁.2.1)) with hxb | hbx
    · exact Or.inl (hD₁ ▸ ⟨hx, hxb⟩)
    · exact Or.inr (hD₂ ▸ ⟨hx, hbx⟩)

lemma insert_covBy_isNonRefinableChainBetween' {P : Type*} [PartialOrder P] {u y b : P}
    (huy : u ⋖ y) {K : Set P} (hK : IsNonRefinableChainBetween y b K) :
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

lemma peel_least_of_isNonRefinableChainBetween' {P : Type*} [PartialOrder P] {a b : P}
    (hab : a < b) {C : Set P} (hC : IsNonRefinableChainBetween a b C) (hfin : C.Finite) :
    ∃ c₁ ∈ C \ {a}, a ⋖ c₁ ∧ c₁ ≤ b ∧ IsNonRefinableChainBetween c₁ b (C \ {a}) ∧
      (C \ {a}).Finite ∧ (C \ {a}).ncard + 1 = C.ncard := by
  obtain ⟨ha, hb, hsub, hnr⟩ := hC
  have hex_least : ∃ c₁ ∈ C \ {a}, ∀ y ∈ C \ {a}, c₁ ≤ y := by
    classical
    suffices ∀ F : Finset P, (↑F : Set P) ⊆ C \ {a} → F.Nonempty →
        ∃ c₁ ∈ F, ∀ y ∈ F, c₁ ≤ y by
      obtain ⟨c₁, hc₁F, hc₁_le⟩ := this hfin.sdiff.toFinset
        (by rw [Set.Finite.coe_toFinset]) (hfin.sdiff.toFinset_nonempty.mpr ⟨b, hb, hab.ne'⟩)
      exact ⟨c₁, hfin.sdiff.mem_toFinset.mp hc₁F,
        fun y hy ↦ hc₁_le y (hfin.sdiff.mem_toFinset.mpr hy)⟩
    intro F
    induction F using Finset.induction_on with
    | empty => rintro _ ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
    | @insert x F hxF ih =>
      intro hF _
      rcases F.eq_empty_or_nonempty with rfl | hFne
      · exact ⟨x, Finset.mem_insert_self x ∅, fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ le_rfl⟩
      · obtain ⟨m, hmF, hm_le⟩ :=
          ih ((Finset.coe_subset.mpr (Finset.subset_insert x F)).trans hF) hFne
        have hx_mem : x ∈ C \ {a} := hF (Finset.mem_coe.mpr (Finset.mem_insert_self x F))
        have hm_mem : m ∈ C \ {a} := hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hmF))
        rcases eq_or_ne x m with rfl | hne
        · exact ⟨x, Finset.mem_insert_self x F, fun y hy ↦ (Finset.mem_insert.mp hy).elim
            (· ▸ le_rfl) (hm_le y)⟩
        · rcases hnr.1.diff hx_mem hm_mem hne with hxm | hmx
          · exact ⟨x, Finset.mem_insert_self x F, fun y hy ↦ (Finset.mem_insert.mp hy).elim
              (· ▸ le_rfl) fun hyF ↦ hxm.trans (hm_le y hyF)⟩
          · exact ⟨m, Finset.mem_insert_of_mem hmF, fun y hy ↦ (Finset.mem_insert.mp hy).elim
              (· ▸ hmx) (hm_le y)⟩
  obtain ⟨c₁, ⟨hc₁C, hc₁_ne⟩, hc₁_least⟩ := hex_least
  have hac₁ : a < c₁ := lt_of_le_of_ne (hsub hc₁C).1 (Ne.symm hc₁_ne)
  have hc₁b : c₁ ≤ b := hc₁_least b ⟨hb, hab.ne'⟩
  have hmaxC := ((isNonRefinableChainBetween_iff_maximal_Icc hab.le).mp
    ⟨ha, hb, hsub, hnr⟩).2.2
  have hcov : a ⋖ c₁ := ⟨hac₁, fun x hax hxc₁ ↦ by
    have hins : IsChain (· ≤ ·) (insert x C) := hnr.1.insert fun y hy _ ↦ by
      by_cases hya : y = a <;>
        [exact Or.inr (hya ▸ hax.le); exact Or.inl (hxc₁.le.trans (hc₁_least y ⟨hy, hya⟩))]
    have heq := hmaxC (insert x C) hins
      (insert_subset ⟨hax.le, hxc₁.le.trans hc₁b⟩ hsub) (subset_insert x C)
    exact (hc₁_least x ⟨heq ▸ mem_insert x C, hax.ne'⟩).not_gt hxc₁⟩
  refine ⟨c₁, ⟨hc₁C, hc₁_ne⟩, hcov, hc₁b, (isNonRefinableChainBetween_iff_maximal_Icc hc₁b).mpr
    ⟨hnr.1.diff, fun y hy ↦ ⟨hc₁_least y hy, (hsub hy.1).2⟩, fun D hD hDIcc hCD ↦ ?_⟩,
    hfin.sdiff, ncard_sdiff_singleton_add_one ha hfin⟩
  have hC_sub : C ⊆ insert a D := fun y hy ↦ by
    by_cases hya : y = a <;> [exact hya ▸ mem_insert a D; exact mem_insert_of_mem a (hCD ⟨hy, hya⟩)]
  have heq := hmaxC (insert a D) (hD.insert fun d hd _ ↦ Or.inl (hac₁.le.trans (hDIcc hd).1))
    (insert_subset ⟨le_rfl, hab.le⟩ fun d hd ↦ ⟨hac₁.le.trans (hDIcc hd).1, (hDIcc hd).2⟩) hC_sub
  exact (insert_sdiff_self_of_notMem fun haD ↦ hac₁.not_ge (hDIcc haD).1).symm.trans
    (congrArg (· \ {a}) heq)

lemma isMaxChain_image_orderIso {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) (S : Set α) :
    IsMaxChain (· ≤ ·) (e '' S) ↔ IsMaxChain (· ≤ ·) S := by
  refine ⟨fun h ↦ ⟨(h.1.preimage _ _ e e.injective fun _ _ hrel ↦ e.map_rel_iff.mp hrel).mono
        (subset_preimage_image e S),
      fun T hT hST ↦ image_injective.mpr e.injective (h.2 (hT.image_of_map_rel _ _ e
        fun _ _ hrel ↦ e.map_rel_iff.mpr hrel) (image_mono hST))⟩,
    fun h ↦ ⟨h.1.image_of_map_rel _ _ e fun _ _ hrel ↦ e.map_rel_iff.mpr hrel,
      fun T hT hST ↦ ?_⟩⟩
  have heq := h.2 (hT.preimage _ _ e e.injective fun _ _ hrel ↦ e.map_rel_iff.mp hrel)
    fun x hx ↦ hST ⟨x, hx, rfl⟩
  calc e '' S = e '' (e ⁻¹' T) := by rw [heq]
    _ = T := e.image_preimage T

end Order

namespace GroupTopologyLattice

section BasicHausdorff

variable {G : Type*} [Group G]

/-- The discrete topology `⊤ : GroupTopologyLattice G` is Hausdorff. -/
@[to_additive /-- The discrete topology `⊤ : AddGroupTopologyLattice G` is Hausdorff. -/]
theorem top_isHausdorff : (⊤ : GroupTopologyLattice G).IsHausdorff := by
  rw [isHausdorff_def, top_toTopSpace]
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  infer_instance

/-- Any group topology finer than a Hausdorff group topology is Hausdorff. -/
@[to_additive /-- Any additive group topology finer than a Hausdorff additive group topology is
Hausdorff. -/]
theorem IsHausdorff.mono {σ τ : GroupTopologyLattice G} (hσ : σ.IsHausdorff) (hle : σ ≤ τ) :
    τ.IsHausdorff :=
  t2Space_antitone (le_iff_toTopSpace.mp hle) hσ

/-- A group topology in which `{1}` is open equals the discrete topology `⊤`. -/
@[to_additive /-- An additive group topology in which `{0}` is open equals the discrete topology
`⊤`. -/]
theorem eq_top_of_isOpen_singleton_one {τ : GroupTopologyLattice G}
    (h1 : τ.IsOpen {(1 : G)}) : τ = ⊤ := by
  apply toTopSpace_injective
  let _ : TopologicalSpace G := τ.toTopSpace
  have _ : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  have _ : DiscreteTopology G := discreteTopology_iff_forall_isOpen.mpr fun U ↦ by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx_nhds : ({x} : Set G) ∈ 𝓝 x := by
      rw [show ({x} : Set G) = (Homeomorph.mulLeft x) '' {(1 : G)} by simp]
      simpa using (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds (h1.mem_nhds rfl)
    exact Filter.mem_of_superset hx_nhds (singleton_subset_iff.mpr hx)
  exact DiscreteTopology.eq_bot

/-- A Hausdorff group topology containing a finite neighborhood of `1` equals `⊤`. -/
@[to_additive /-- A Hausdorff additive group topology containing a finite neighborhood of `0`
equals `⊤`. -/]
theorem eq_top_of_finite_nhds_one {τ : GroupTopologyLattice G} (hH : τ.IsHausdorff)
    {W : Set G} (hW : W ∈ τ.nhds 1) (hfin : W.Finite) : τ = ⊤ := by
  apply eq_top_of_isOpen_singleton_one
  let _ : TopologicalSpace G := τ.toTopSpace
  have _ : T2Space G := hH
  have hW' : W ∈ 𝓝 (1 : G) := hW
  have heq : ({(1 : G)} : Set G) = interior W \ (W \ {(1 : G)}) := by
    ext y
    simp only [mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
    refine ⟨fun hy ↦ ?_, fun ⟨hyW, himp⟩ ↦ himp (interior_subset hyW)⟩
    rw [hy]
    exact ⟨mem_interior_iff_mem_nhds.mpr hW', fun _ ↦ rfl⟩
  rw [isOpen_def, heq]
  exact isOpen_interior.sdiff hfin.sdiff.isClosed

/-- A Hausdorff group topology on a finite group is discrete (`⊤`). -/
@[to_additive /-- A Hausdorff additive group topology on a finite additive group is discrete
(`⊤`). -/]
theorem eq_top_of_isHausdorff_of_finite [Finite G] {τ : GroupTopologyLattice G}
    (hτ : τ.IsHausdorff) : τ = ⊤ :=
  eq_top_of_finite_nhds_one hτ Filter.univ_mem Set.finite_univ

end BasicHausdorff

section KMaximal

variable {G : Type*} [Group G]

/-- A Hausdorff group topology `τ` on `G` is *$k$-maximal* (`τ ∈ 𝒜_k(G)`) if every non-refinable
chain from `τ` to the discrete topology `⊤` is finite of cardinality `k + 1` (length `k`). -/
@[to_additive
/-- A Hausdorff additive group topology `τ` on `G` is *$k$-maximal* (`τ ∈ 𝒜_k(G)`) if every
non-refinable chain from `τ` to the discrete topology `⊤` is finite of cardinality `k + 1`
(length `k`). -/]
def IsKMaximal (k : ℕ) (τ : GroupTopologyLattice G) : Prop :=
  τ.IsHausdorff ∧
    ∀ C : Set (GroupTopologyLattice G),
      Order.IsNonRefinableChainBetween τ ⊤ C → C.Finite ∧ C.ncard = k + 1

@[to_additive]
lemma isKMaximal_def (k : ℕ) (τ : GroupTopologyLattice G) :
    IsKMaximal k τ = (τ.IsHausdorff ∧ ∀ C : Set (GroupTopologyLattice G),
      Order.IsNonRefinableChainBetween τ ⊤ C → C.Finite ∧ C.ncard = k + 1) := rfl

@[to_additive (attr := simp, grind =)]
lemma isKMaximal_iff {k : ℕ} {τ : GroupTopologyLattice G} :
    IsKMaximal k τ ↔ τ.IsHausdorff ∧ ∀ C : Set (GroupTopologyLattice G),
      Order.IsNonRefinableChainBetween τ ⊤ C → C.Finite ∧ C.ncard = k + 1 := Iff.rfl

/-- `0`-maximality characterizes the discrete topology `⊤`. -/
@[to_additive /-- `0`-maximality characterizes the discrete topology `⊤`. -/]
theorem isKMaximal_zero_iff {τ : GroupTopologyLattice G} :
    IsKMaximal 0 τ ↔ τ = ⊤ := by
  refine ⟨fun ⟨_, hlen⟩ ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := Order.exists_isNonRefinableChainBetween (le_top : τ ≤ ⊤)
    obtain ⟨hfin, hcard⟩ := hlen C hC
    by_contra hne
    have hle := ncard_le_ncard (insert_subset hC.1 (singleton_subset_iff.mpr hC.2.1)) hfin
    rw [ncard_pair hne, hcard] at hle
    omega
  · rintro rfl
    refine ⟨top_isHausdorff, fun C hC ↦ ?_⟩
    rw [Order.isNonRefinableChainBetween_self_iff.mp hC]
    exact ⟨finite_singleton ⊤, ncard_singleton ⊤⟩

/-- `1`-maximality characterizes Hausdorff coatoms (`τ ⋖ ⊤`) in `GroupTopologyLattice G`. -/
theorem isKMaximal_one_iff {τ : GroupTopologyLattice G} :
    IsKMaximal 1 τ ↔ τ.IsHausdorff ∧ τ ⋖ ⊤ := by
  refine ⟨fun ⟨hH, hlen⟩ ↦ ⟨hH, ?_⟩, fun ⟨hH, hcov⟩ ↦ ⟨hH, fun C hC ↦ ?_⟩⟩
  · have hne : τ ≠ ⊤ := by
      rintro rfl
      obtain ⟨_, hcard⟩ := hlen {⊤} (Order.isNonRefinableChainBetween_self_iff.mpr rfl)
      rw [ncard_singleton] at hcard
      omega
    have hlt : τ < ⊤ := lt_top_iff_ne_top.mpr hne
    refine (Order.isNonRefinableChainBetween_pair_iff_covBy hlt).mp ?_
    obtain ⟨C, hC⟩ := Order.exists_isNonRefinableChainBetween hlt.le
    obtain ⟨hfin, hcard⟩ := hlen C hC
    have heq : ({τ, ⊤} : Set (GroupTopologyLattice G)) = C :=
      eq_of_subset_of_ncard_le (insert_subset hC.1 (singleton_subset_iff.mpr hC.2.1))
        (by rw [ncard_pair hlt.ne, hcard]) hfin
    rwa [heq]
  · have hC_eq : C = {τ, ⊤} := Subset.antisymm (hcov.wcovBy.Icc_eq ▸ hC.2.2.1)
      (insert_subset hC.1 (singleton_subset_iff.mpr hC.2.1))
    rw [hC_eq]
    exact ⟨Set.toFinite _, ncard_pair hcov.ne⟩

/-- For every `k : ℕ`, the set `{τ : GroupTopologyLattice G | IsKMaximal k τ}` is an antichain. -/
@[to_additive /-- For every `k : ℕ`, the set `{τ : AddGroupTopologyLattice G | IsKMaximal k τ}`
is an antichain. -/]
theorem isAntichain_setOf_isKMaximal (k : ℕ) :
    IsAntichain (· ≤ ·) {τ : GroupTopologyLattice G | IsKMaximal k τ} := by
  intro τ₁ h₁ τ₂ h₂ hne hle
  obtain ⟨C₁, hC₁⟩ := Order.exists_isNonRefinableChainBetween hle
  obtain ⟨C₂, hC₂⟩ := Order.exists_isNonRefinableChainBetween (le_top : τ₂ ≤ ⊤)
  obtain ⟨hU_fin, hU_card⟩ := h₁.2 (C₁ ∪ C₂) (Order.isNonRefinableChainBetween_union hC₁ hC₂)
  obtain ⟨_, hC₂_card⟩ := h₂.2 C₂ hC₂
  have heq : C₂ = C₁ ∪ C₂ := eq_of_subset_of_ncard_le subset_union_right (by omega) hU_fin
  exact hne (le_antisymm hle (hC₂.2.2.1 (heq ▸ Or.inl hC₁.1)).1)

/-- Zorn's lemma existence of a maximal Hausdorff group topology (`IsKMaximal 1`) refining any
given non-discrete Hausdorff group topology `τ₀ < ⊤`. -/
theorem exists_isKMaximal_one_of_lt_top {τ₀ : GroupTopologyLattice G}
    (hτ₀ : τ₀.IsHausdorff) (hlt : τ₀ < ⊤) :
    ∃ τ : GroupTopologyLattice G, τ₀ ≤ τ ∧ IsKMaximal 1 τ := by
  let S : Set (GroupTopologyLattice G) := {τ | τ₀ ≤ τ ∧ τ.IsHausdorff ∧ τ < ⊤}
  have hchain_ub : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ σ₀ ∈ C, ∃ u ∈ S, ∀ σ ∈ C, σ ≤ u := by
    intro C hCS hC σ₀ hσ₀C
    have hσ₀S : τ₀ ≤ σ₀ ∧ σ₀.IsHausdorff ∧ σ₀ < ⊤ := hCS hσ₀C
    refine ⟨sSup C, ⟨hσ₀S.1.trans (le_sSup hσ₀C), hσ₀S.2.1.mono (le_sSup hσ₀C), ?_⟩,
      fun _ hσ ↦ le_sSup hσ⟩
    rw [lt_top_iff_ne_top]
    intro heq
    classical
    have h1_nhds : ({(1 : G)} : Set G) ∈ @_root_.nhds G (⨅ σ ∈ C, σ.toTopSpace) 1 := by
      have h_sSup_top : (sSup C).toTopSpace = ⨅ σ ∈ C, σ.toTopSpace := by
        change (OrderDual.ofDual (sSup C)).toTopologicalSpace = _
        rw [ofDual_sSup, GroupTopology.toTopologicalSpace_sInf, sInf_image]
        rfl
      rw [← h_sSup_top, heq, top_toTopSpace]
      let _ : TopologicalSpace G := ⊥
      have _ : DiscreteTopology G := ⟨rfl⟩
      exact (isOpen_discrete {(1 : G)}).mem_nhds rfl
    rw [nhds_iInf] at h1_nhds
    have hex_fin : ∃ F : Finset (GroupTopologyLattice G),
        (↑F : Set (GroupTopologyLattice G)) ⊆ C ∧ ({(1 : G)} : Set G) ∈ ⨅ σ ∈ F, σ.nhds 1 := by
      refine Filter.iInf_sets_induct h1_nhds ⟨∅, by simp, by simp⟩ ?_
      rintro σ S₁ S₂ hS₁ ⟨F, hFC, hS₂⟩
      by_cases hσC : σ ∈ C
      · have hS₁' : S₁ ∈ σ.nhds 1 := by
          rw [nhds_iInf, iInf_pos hσC] at hS₁
          exact hS₁
        refine ⟨insert σ F, by rw [Finset.coe_insert]; exact insert_subset hσC hFC, ?_⟩
        rw [show (⨅ τ ∈ insert σ F, τ.nhds 1) = σ.nhds 1 ⊓ ⨅ τ ∈ F, τ.nhds 1 by
          simp [Finset.mem_insert, iInf_or, iInf_inf_eq]]
        exact Filter.inter_mem_inf hS₁' hS₂
      · rw [nhds_iInf, iInf_neg hσC, Filter.mem_top] at hS₁
        subst hS₁
        exact ⟨F, hFC, by simpa using hS₂⟩
    obtain ⟨F, hFC, hF_nhds⟩ := hex_fin
    have hex_max : ∀ F : Finset (GroupTopologyLattice G),
        (↑F : Set (GroupTopologyLattice G)) ⊆ C → ∃ τm ∈ C, ∀ σ ∈ F, σ ≤ τm := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨σ₀, hσ₀C, by simp⟩
      | @insert a F ha ih =>
        intro hFC
        obtain ⟨τm, hτmC, hτm_ub⟩ := ih (subset_trans (Finset.coe_subset.mpr
          (Finset.subset_insert a F)) hFC)
        have haC : a ∈ C := hFC (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
        rcases hC.total haC hτmC with ha_le | hτm_le
        · exact ⟨τm, hτmC, fun σ hσ ↦ (Finset.mem_insert.mp hσ).elim (· ▸ ha_le) (hτm_ub σ)⟩
        · exact ⟨a, haC, fun σ hσ ↦
            (Finset.mem_insert.mp hσ).elim (· ▸ le_rfl) fun h ↦ (hτm_ub σ h).trans hτm_le⟩
    obtain ⟨τm, hτmC, hτm_ub⟩ := hex_max F hFC
    have h1_τm : ({(1 : G)} : Set G) ∈ τm.nhds 1 :=
      (le_iInf₂ fun σ hσF ↦ le_iff_nhds_one.mp (hτm_ub σ hσF)) hF_nhds
    exact (hCS hτmC).2.2.ne
      (eq_top_of_finite_nhds_one (hCS hτmC).2.1 h1_τm (Set.finite_singleton 1))
  obtain ⟨τ, -, hτmax⟩ := zorn_le_nonempty₀ S hchain_ub τ₀ ⟨le_rfl, hτ₀, hlt⟩
  have hτS : τ₀ ≤ τ ∧ τ.IsHausdorff ∧ τ < ⊤ := hτmax.prop
  refine ⟨τ, hτS.1, isKMaximal_one_iff.mpr ⟨hτS.2.1, hτS.2.2, fun σ hτσ hσ_top ↦ ?_⟩⟩
  exact hτσ.ne (hτmax.eq_of_le ⟨hτS.1.trans hτσ.le, hτS.2.1.mono hτσ.le, hσ_top⟩ hτσ.le)

/-- Transport of `IsKMaximal` across `GroupTopology.mulAddLatticeOrderIso`. -/
theorem mulAddLatticeOrderIso_isKMaximal_iff {G : Type*} [AddGroup G] (k : ℕ)
    (τ : GroupTopologyLattice (Multiplicative G)) :
    (GroupTopology.mulAddLatticeOrderIso G τ).IsKMaximal k ↔ τ.IsKMaximal k := by
  let e := GroupTopology.mulAddLatticeOrderIso G
  have htop : e ⊤ = ⊤ := e.map_top
  refine ⟨fun ⟨hH, hlen⟩ ↦ ⟨(GroupTopology.mulAddLatticeOrderIso_isHausdorff_iff τ).mp hH,
      fun C hC ↦ ?_⟩,
    fun ⟨hH, hlen⟩ ↦ ⟨(GroupTopology.mulAddLatticeOrderIso_isHausdorff_iff τ).mpr hH,
      fun D hD ↦ ?_⟩⟩
  · have hCe : Order.IsNonRefinableChainBetween (e τ) ⊤ (e '' C) := by
      obtain ⟨hC_chain, hC_sub, hC_max⟩ :=
        (Order.isNonRefinableChainBetween_iff_maximal_Icc hC.le).mp hC
      refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (htop ▸ e.map_rel_iff.mpr hC.le)).mpr
        ⟨hC_chain.image_of_map_rel _ _ e fun _ _ h ↦ e.map_rel_iff.mpr h, ?_,
          fun D hD hDIcc hsub ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨e.map_rel_iff.mpr (hC_sub hx).1, htop ▸ e.map_rel_iff.mpr (hC_sub hx).2⟩
      · have hpre_eq := hC_max (e ⁻¹' D)
          (hD.preimage _ _ e e.injective fun _ _ h ↦ e.map_rel_iff.mp h)
          (fun x hx ↦ ⟨e.map_rel_iff.mp (hDIcc hx).1, e.map_rel_iff.mp (htop ▸ (hDIcc hx).2)⟩)
          (fun x hx ↦ hsub ⟨x, hx, rfl⟩)
        rw [← hpre_eq, e.image_preimage]
    obtain ⟨hfin, hcard⟩ := hlen (e '' C) hCe
    exact ⟨hfin.of_finite_image e.injective.injOn,
      (ncard_image_of_injective C e.injective).symm.trans hcard⟩
  · have hsymm_top : e.symm ⊤ = ⊤ := e.symm.map_top
    have hDe : Order.IsNonRefinableChainBetween τ ⊤ (e.symm '' D) := by
      obtain ⟨hD_chain, hD_sub, hD_max⟩ :=
        (Order.isNonRefinableChainBetween_iff_maximal_Icc hD.le).mp hD
      rw [← e.symm_apply_apply τ, ← hsymm_top]
      refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (e.symm.map_rel_iff.mpr hD.le)).mpr
        ⟨hD_chain.image_of_map_rel _ _ e.symm fun _ _ h ↦ e.symm.map_rel_iff.mpr h, ?_,
          fun C hC hCIcc hsub ↦ ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨e.symm.map_rel_iff.mpr (hD_sub hy).1, e.symm.map_rel_iff.mpr (hD_sub hy).2⟩
      · have hpre_eq := hD_max (e.symm ⁻¹' C)
          (hC.preimage _ _ e.symm e.symm.injective fun _ _ h ↦ e.symm.map_rel_iff.mp h)
          (fun y hy ↦ ⟨e.symm.map_rel_iff.mp (hCIcc hy).1, e.symm.map_rel_iff.mp (hCIcc hy).2⟩)
          (fun y hy ↦ hsub ⟨y, hy, rfl⟩)
        rw [← hpre_eq, e.symm.image_preimage]
    obtain ⟨hfin, hcard⟩ := hlen (e.symm '' D) hDe
    exact ⟨hfin.of_finite_image e.symm.injective.injOn,
      (ncard_image_of_injective D e.symm.injective).symm.trans hcard⟩

theorem mulAddLatticeOrderIso_symm_isKMaximal_iff {G : Type*} [AddGroup G] (k : ℕ)
    (σ : AddGroupTopologyLattice G) :
    ((GroupTopology.mulAddLatticeOrderIso G).symm σ).IsKMaximal k ↔ σ.IsKMaximal k := by
  rw [← mulAddLatticeOrderIso_isKMaximal_iff, OrderIso.apply_symm_apply]

end KMaximal

end GroupTopologyLattice

namespace AddGroupTopologyLattice

/-- `1`-maximality characterizes Hausdorff coatoms (`τ ⋖ ⊤`) in `AddGroupTopologyLattice G`. -/
theorem isKMaximal_one_iff {G : Type*} [AddGroup G] {τ : AddGroupTopologyLattice G} :
    IsKMaximal 1 τ ↔ τ.IsHausdorff ∧ τ ⋖ ⊤ := by
  let e := GroupTopology.mulAddLatticeOrderIso G
  have hcov_iff : e.symm τ ⋖ e.symm ⊤ ↔ τ ⋖ ⊤ := by
    refine ⟨fun ⟨hlt, hno⟩ ↦ ⟨e.symm.lt_iff_lt.mp hlt, fun z hτz hztop ↦
        hno (e.symm.lt_iff_lt.mpr hτz) (e.symm.lt_iff_lt.mpr hztop)⟩,
      fun ⟨hlt, hno⟩ ↦ ⟨e.symm.lt_iff_lt.mpr hlt, fun w hτw hwtop ↦ ?_⟩⟩
    have hw : e.symm (e w) = w := e.symm_apply_apply w
    exact hno (e.symm.lt_iff_lt.mp (hw.symm ▸ hτw)) (e.symm.lt_iff_lt.mp (hw.symm ▸ hwtop))
  rw [← GroupTopologyLattice.mulAddLatticeOrderIso_symm_isKMaximal_iff,
    GroupTopologyLattice.isKMaximal_one_iff,
    GroupTopology.mulAddLatticeOrderIso_symm_isHausdorff_iff, ← e.symm.map_top, hcov_iff]

/-- Zorn's lemma existence of a maximal Hausdorff additive group topology (`IsKMaximal 1`) refining
any given non-discrete Hausdorff additive group topology `τ₀ < ⊤`. -/
theorem exists_isKMaximal_one_of_lt_top {G : Type*} [AddGroup G] {τ₀ : AddGroupTopologyLattice G}
    (hτ₀ : τ₀.IsHausdorff) (hlt : τ₀ < ⊤) :
    ∃ τ : AddGroupTopologyLattice G, τ₀ ≤ τ ∧ IsKMaximal 1 τ := by
  let e := GroupTopology.mulAddLatticeOrderIso G
  obtain ⟨τ, hle, hτ⟩ := GroupTopologyLattice.exists_isKMaximal_one_of_lt_top
    ((GroupTopology.mulAddLatticeOrderIso_symm_isHausdorff_iff τ₀).mpr hτ₀)
    (by rw [← e.symm.map_top]; exact e.symm.lt_iff_lt.mpr hlt)
  exact ⟨e τ, e.apply_symm_apply τ₀ ▸ e.map_rel_iff.mpr hle,
    (GroupTopologyLattice.mulAddLatticeOrderIso_isKMaximal_iff 1 τ).mpr hτ⟩

/-- The Bohr topology on any infinite abelian group `G` is strictly coarser than `⊤`. -/
theorem bohr_lt_top_of_infinite (G : Type*) [AddCommGroup G] [Infinite G] :
    OrderDual.toDual (Bohr.addGroupTopology G) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro heq
  let _ : TopologicalSpace G := (Bohr.addGroupTopology G).toTopologicalSpace
  have _ : DiscreteTopology G := ⟨congrArg toTopSpace heq⟩
  let e : G ≃ₜ Bohr G := ⟨(Bohr.toBohr (G := G)).toEquiv, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩
  exact Bohr.not_firstCountableTopology_of_infinite e.symm.isInducing.firstCountableTopology

/-- Every infinite abelian group admits a maximal Hausdorff additive group topology
(`IsKMaximal 1`), obtained by applying Zorn's lemma above `Bohr.addGroupTopology G`. -/
theorem exists_isKMaximal_one_of_infinite (G : Type*) [AddCommGroup G] [Infinite G] :
    ∃ τ : AddGroupTopologyLattice G, τ.IsKMaximal 1 :=
  let ⟨τ, _, hτ⟩ := exists_isKMaximal_one_of_lt_top
    (Bohr.t2Space_addGroupTopology G) (bohr_lt_top_of_infinite G)
  ⟨τ, hτ⟩

/-- In the modular lattice `AddGroupTopologyLattice G` of an abelian group `G`, a Hausdorff
topology covered by a `k`-maximal topology is `(k + 1)`-maximal. -/
theorem isKMaximal_succ_of_covBy {G : Type*} [AddCommGroup G] {k : ℕ}
    {τ' τ : AddGroupTopologyLattice G} (hH : τ'.IsHausdorff) (hcov : τ' ⋖ τ)
    (hk : τ.IsKMaximal k) : τ'.IsKMaximal (k + 1) := by
  refine ⟨hH, fun C hC ↦ ?_⟩
  obtain ⟨K, hK⟩ := Order.exists_isNonRefinableChainBetween (le_top : τ ≤ ⊤)
  obtain ⟨hK_fin, hK_card⟩ := hk.2 K hK
  obtain ⟨hins, hnotMem⟩ := Order.insert_covBy_isNonRefinableChainBetween' hcov hK
  obtain ⟨hC_fin, heq⟩ := (hasJordanHolderChainCondition G).finite_and_ncard_eq_of_finite
    hins hC (hK_fin.insert τ')
  rw [ncard_insert_of_notMem hnotMem hK_fin, hK_card] at heq
  exact ⟨hC_fin, heq.symm⟩

end AddGroupTopologyLattice

/-! ### Property $P_k$ and Property Q (Section 1, Line 164; Section 3, Lines 660–681) -/

namespace Group

/-- A group `G` satisfies *property $P_k$* if every infinite maximal chain of Hausdorff group
topologies on `G` intersects `{τ : GroupTopologyLattice G | τ.IsKMaximal k}`. -/
@[to_additive AddGroup.HasPropertyP
/-- An additive group `G` satisfies *property $P_k$* if every infinite maximal chain of Hausdorff
additive group topologies on `G` intersects `{τ : AddGroupTopologyLattice G | τ.IsKMaximal k}`. -/]
def HasPropertyP (k : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ C : Set (GroupTopologyLattice G),
    (∀ τ ∈ C, τ.IsHausdorff) →
    IsMaxChain (· ≤ ·)
      (Subtype.val ⁻¹' C : Set {τ : GroupTopologyLattice G // τ.IsHausdorff}) →
    C.Infinite →
    ∃ τ ∈ C, τ.IsKMaximal k

@[to_additive AddGroup.hasPropertyP_def]
lemma hasPropertyP_def (k : ℕ) (G : Type*) [Group G] :
    HasPropertyP k G = (∀ C : Set (GroupTopologyLattice G),
      (∀ τ ∈ C, τ.IsHausdorff) →
      IsMaxChain (· ≤ ·)
        (Subtype.val ⁻¹' C : Set {τ : GroupTopologyLattice G // τ.IsHausdorff}) →
      C.Infinite →
      ∃ τ ∈ C, τ.IsKMaximal k) := rfl

@[to_additive (attr := simp, grind =) AddGroup.hasPropertyP_iff]
lemma hasPropertyP_iff {k : ℕ} {G : Type*} [Group G] :
    HasPropertyP k G ↔ ∀ C : Set (GroupTopologyLattice G),
      (∀ τ ∈ C, τ.IsHausdorff) →
      IsMaxChain (· ≤ ·)
        (Subtype.val ⁻¹' C : Set {τ : GroupTopologyLattice G // τ.IsHausdorff}) →
      C.Infinite →
      ∃ τ ∈ C, τ.IsKMaximal k := Iff.rfl

/-- Equivalence between maximal chains in the subtype of Hausdorff group topologies and
non-refinable chains in `GroupTopologyLattice G` containing `⊤` with no strict Hausdorff lower
bound outside `C`. -/
@[to_additive AddGroup.isMaxChain_hausdorff_iff_isNonRefinableChain
/-- Equivalence between maximal chains in the subtype of Hausdorff additive group topologies and
non-refinable chains in `AddGroupTopologyLattice G` containing `⊤` with no strict Hausdorff lower
bound outside `C`. -/]
theorem isMaxChain_hausdorff_iff_isNonRefinableChain {G : Type*} [Group G]
    {C : Set (GroupTopologyLattice G)} (hH : ∀ τ ∈ C, τ.IsHausdorff) :
    IsMaxChain (· ≤ ·)
        (Subtype.val ⁻¹' C : Set {τ : GroupTopologyLattice G // τ.IsHausdorff}) ↔
      Order.IsNonRefinableChain C ∧ ⊤ ∈ C ∧
        ∀ c : GroupTopologyLattice G, c.IsHausdorff → (∀ d ∈ C, c ≤ d) → c ∈ C := by
  let S : Set {τ : GroupTopologyLattice G // τ.IsHausdorff} := Subtype.val ⁻¹' C
  have hcoe : Subtype.val '' S = C := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, hH x hx⟩, hx, rfl⟩⟩
  refine ⟨fun hmax ↦
      ⟨Order.isNonRefinableChain_iff_insert.mpr ⟨?_, fun c ⟨d₁, hd₁, hd₁c⟩ _ hins ↦ ?_⟩,
        ?_, fun c hcH hlow ↦ ?_⟩,
    fun ⟨hnr, htop, hlow⟩ ↦ ⟨hnr.1.preimage _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h,
      fun T hT hCT ↦ Subset.antisymm hCT fun x hxT ↦ ?_⟩⟩
  · rw [← hcoe]
    exact hmax.1.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h
  · let x : {τ : GroupTopologyLattice G // τ.IsHausdorff} := ⟨c, (hH d₁ hd₁).mono hd₁c⟩
    have hins_sub : IsChain (· ≤ ·) (insert x S) :=
      (hins.preimage _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h).mono fun y hy ↦
        hy.elim (fun h ↦ h ▸ mem_insert c C) fun h ↦ mem_insert_of_mem c h
    have heq : S = insert x S := hmax.2 hins_sub (subset_insert x S)
    change x ∈ S
    rw [heq]
    exact mem_insert x S
  · let t : {τ : GroupTopologyLattice G // τ.IsHausdorff} :=
      ⟨⊤, GroupTopologyLattice.top_isHausdorff⟩
    have hins_sub : IsChain (· ≤ ·) (insert t S) :=
      hmax.1.insert fun _ _ _ ↦ Or.inr (le_top : _ ≤ (⊤ : GroupTopologyLattice G))
    have heq : S = insert t S := hmax.2 hins_sub (subset_insert t S)
    change t ∈ S
    rw [heq]
    exact mem_insert t S
  · let x : {τ : GroupTopologyLattice G // τ.IsHausdorff} := ⟨c, hcH⟩
    have hins_sub : IsChain (· ≤ ·) (insert x S) :=
      hmax.1.insert fun y hy _ ↦ Or.inl (hlow y.1 hy)
    have heq : S = insert x S := hmax.2 hins_sub (subset_insert x S)
    change x ∈ S
    rw [heq]
    exact mem_insert x S
  · have hC_sub_T : C ⊆ Subtype.val '' T := hcoe ▸ image_mono hCT
    have hx_mem : x.1 ∈ Subtype.val '' T := ⟨x, hxT, rfl⟩
    have hins : IsChain (· ≤ ·) (insert x.1 C) :=
      (hT.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h).mono (insert_subset hx_mem hC_sub_T)
    change x.1 ∈ C
    by_cases hbelow : ∀ d ∈ C, x.1 ≤ d
    · exact hlow x.1 x.2 hbelow
    · push Not at hbelow
      obtain ⟨d₁, hd₁, hnot_le⟩ := hbelow
      have hd₁_le : d₁ ≤ x.1 :=
        (hins.total (mem_insert_of_mem x.1 hd₁) (mem_insert x.1 C)).resolve_right hnot_le
      exact (Order.isNonRefinableChain_iff_insert.mp hnr).2 x.1
        ⟨d₁, hd₁, hd₁_le⟩ ⟨⊤, htop, le_top⟩ hins

/-- Transport of `HasPropertyP` across `GroupTopology.mulAddLatticeOrderIso`. -/
theorem hasPropertyP_multiplicative_iff (k : ℕ) (G : Type*) [AddGroup G] :
    Group.HasPropertyP k (Multiplicative G) ↔ AddGroup.HasPropertyP k G := by
  let e := GroupTopology.mulAddLatticeOrderIso G
  let eH : {τ : GroupTopologyLattice (Multiplicative G) // τ.IsHausdorff} ≃o
      {σ : AddGroupTopologyLattice G // σ.IsHausdorff} :=
    { toFun := fun τ ↦ ⟨e τ.1, (GroupTopology.mulAddLatticeOrderIso_isHausdorff_iff τ.1).mpr τ.2⟩
      invFun := fun σ ↦ ⟨e.symm σ.1,
        (GroupTopology.mulAddLatticeOrderIso_symm_isHausdorff_iff σ.1).mpr σ.2⟩
      left_inv := fun τ ↦ Subtype.ext (e.symm_apply_apply τ.1)
      right_inv := fun σ ↦ Subtype.ext (e.apply_symm_apply σ.1)
      map_rel_iff' := e.map_rel_iff' }
  refine ⟨fun hM D hDH hDmax hDinf ↦ ?_, fun hA C hCH hCmax hCinf ↦ ?_⟩
  · let C : Set (GroupTopologyLattice (Multiplicative G)) := e.symm '' D
    have hCH : ∀ τ ∈ C, τ.IsHausdorff := by
      rintro _ ⟨σ, hσ, rfl⟩
      exact (GroupTopology.mulAddLatticeOrderIso_symm_isHausdorff_iff σ).mpr (hDH σ hσ)
    have hpre_eq : (Subtype.val ⁻¹' C : Set {τ // τ.IsHausdorff}) =
        eH.symm '' (Subtype.val ⁻¹' D : Set {σ // σ.IsHausdorff}) := by
      ext τ
      exact ⟨fun ⟨σ, hσ, hστ⟩ ↦ ⟨⟨σ, hDH σ hσ⟩, hσ, Subtype.ext hστ⟩,
        fun ⟨σ, hσ, hστ⟩ ↦ ⟨σ.1, hσ, congrArg Subtype.val hστ⟩⟩
    have hCmax : IsMaxChain (· ≤ ·) (Subtype.val ⁻¹' C : Set {τ // τ.IsHausdorff}) := by
      rw [hpre_eq]
      exact (Order.isMaxChain_image_orderIso eH.symm _).mpr hDmax
    obtain ⟨_, ⟨σ, hσD, rfl⟩, hσk⟩ := hM C hCH hCmax (hDinf.image e.symm.injective.injOn)
    exact ⟨σ, hσD, (GroupTopologyLattice.mulAddLatticeOrderIso_symm_isKMaximal_iff k σ).mp hσk⟩
  · let D : Set (AddGroupTopologyLattice G) := e '' C
    have hDH : ∀ σ ∈ D, σ.IsHausdorff := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact (GroupTopology.mulAddLatticeOrderIso_isHausdorff_iff τ).mpr (hCH τ hτ)
    have hpre_eq : (Subtype.val ⁻¹' D : Set {σ // σ.IsHausdorff}) =
        eH '' (Subtype.val ⁻¹' C : Set {τ // τ.IsHausdorff}) := by
      ext σ
      exact ⟨fun ⟨τ, hτ, hτσ⟩ ↦ ⟨⟨τ, hCH τ hτ⟩, hτ, Subtype.ext hτσ⟩,
        fun ⟨τ, hτ, hτσ⟩ ↦ ⟨τ.1, hτ, congrArg Subtype.val hτσ⟩⟩
    have hDmax : IsMaxChain (· ≤ ·) (Subtype.val ⁻¹' D : Set {σ // σ.IsHausdorff}) := by
      rw [hpre_eq]
      exact (Order.isMaxChain_image_orderIso eH _).mpr hCmax
    obtain ⟨_, ⟨τ, hτC, rfl⟩, hτk⟩ := hA D hDH hDmax (hCinf.image e.injective.injOn)
    exact ⟨τ, hτC, (GroupTopologyLattice.mulAddLatticeOrderIso_isKMaximal_iff k τ).mp hτk⟩

end Group

namespace GroupTopologyLattice

/-- A Hausdorff group topology `τ` on `G` satisfies *Property Q* if every chain in
`{σ : GroupTopologyLattice G | σ.IsHausdorff ∧ σ < τ}` admits an upper bound in that set. -/
@[to_additive
/-- A Hausdorff additive group topology `τ` on `G` satisfies *Property Q* if every chain in
`{σ : AddGroupTopologyLattice G | σ.IsHausdorff ∧ σ < τ}` admits an upper bound in that set. -/]
def HasPropertyQ {G : Type*} [Group G] (τ : GroupTopologyLattice G) : Prop :=
  τ.IsHausdorff ∧
    ∀ C : Set (GroupTopologyLattice G),
      IsChain (· ≤ ·) C →
      (∀ σ ∈ C, σ.IsHausdorff ∧ σ < τ) →
      ∃ u : GroupTopologyLattice G, u.IsHausdorff ∧ u < τ ∧ ∀ σ ∈ C, σ ≤ u

@[to_additive]
lemma hasPropertyQ_def {G : Type*} [Group G] (τ : GroupTopologyLattice G) :
    HasPropertyQ τ = (τ.IsHausdorff ∧ ∀ C : Set (GroupTopologyLattice G),
      IsChain (· ≤ ·) C →
      (∀ σ ∈ C, σ.IsHausdorff ∧ σ < τ) →
      ∃ u : GroupTopologyLattice G, u.IsHausdorff ∧ u < τ ∧ ∀ σ ∈ C, σ ≤ u) := rfl

@[to_additive (attr := simp, grind =)]
lemma hasPropertyQ_iff {G : Type*} [Group G] {τ : GroupTopologyLattice G} :
    HasPropertyQ τ ↔ τ.IsHausdorff ∧ ∀ C : Set (GroupTopologyLattice G),
      IsChain (· ≤ ·) C →
      (∀ σ ∈ C, σ.IsHausdorff ∧ σ < τ) →
      ∃ u : GroupTopologyLattice G, u.IsHausdorff ∧ u < τ ∧ ∀ σ ∈ C, σ ≤ u := Iff.rfl

end GroupTopologyLattice

namespace AddGroup

/-- Downward inheritance of Property $P_k$ for abelian groups: $P_{k+1} \Rightarrow P_k$
(`lattice.tex`, Lemma `\label{le0}`). -/
theorem HasPropertyP.of_succ {G : Type*} [AddCommGroup G] {k : ℕ}
    (hPk1 : HasPropertyP (k + 1) G) : HasPropertyP k G := by
  intro C hCH hCmax hCinf
  obtain ⟨τ', hτ'C, hτ'k1⟩ := hPk1 C hCH hCmax hCinf
  have hC_iff := (isMaxChain_hausdorff_iff_isNonRefinableChain hCH).mp hCmax
  let I : Set (AddGroupTopologyLattice G) := C ∩ Set.Icc τ' ⊤
  have hI_nr : Order.IsNonRefinableChainBetween τ' ⊤ I := by
    refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (le_top : τ' ≤ ⊤)).mpr
      ⟨hC_iff.1.1.mono inter_subset_left, inter_subset_right,
        fun D hD hDIcc hID ↦ Subset.antisymm (fun d hdD ↦ ?_) hID⟩
    have hins : IsChain (· ≤ ·) (insert d C) := by
      refine hC_iff.1.1.insert fun x hxC _ ↦ ?_
      by_cases hτ'x : τ' ≤ x
      · exact hD.total hdD (hID ⟨hxC, hτ'x, le_top⟩)
      · exact Or.inr (((hC_iff.1.1.total hxC hτ'C).resolve_right hτ'x).trans (hDIcc hdD).1)
    exact ⟨(Order.isNonRefinableChain_iff_insert.mp hC_iff.1).2 d
      ⟨τ', hτ'C, (hDIcc hdD).1⟩ ⟨⊤, hC_iff.2.1, le_top⟩ hins, hDIcc hdD⟩
  obtain ⟨hI_fin, hI_card⟩ := hτ'k1.2 I hI_nr
  have hτ'_lt : τ' < ⊤ := lt_of_le_of_ne le_top fun heq ↦ by
    subst heq
    rw [Order.isNonRefinableChainBetween_self_iff.mp hI_nr, ncard_singleton] at hI_card
    omega
  obtain ⟨τ, ⟨hτI, -⟩, -, -, hI'_nr, hI'_fin, hI'_card⟩ :=
    Order.peel_least_of_isNonRefinableChainBetween' hτ'_lt hI_nr hI_fin
  refine ⟨τ, hτI.1, hCH τ hτI.1, fun M hM ↦ ?_⟩
  obtain ⟨hM_fin, heq⟩ := (AddGroupTopologyLattice.hasJordanHolderChainCondition G)
    |>.finite_and_ncard_eq_of_finite hI'_nr hM hI'_fin
  exact ⟨hM_fin, by omega⟩

/-- Inductive characterization of Property $P_{k+1}$ (`lattice.tex`, Lemma `\label{le0}`): for an
abelian group `G` in which no $k$-maximal topology is minimal Hausdorff, `G` satisfies $P_{k+1}$ if
and only if `G` satisfies $P_k$ and every $k$-maximal topology possesses Property Q. -/
theorem hasPropertyP_succ_iff {G : Type*} [AddCommGroup G] (k : ℕ)
    (h_not_min : ∀ τ : AddGroupTopologyLattice G, τ.IsKMaximal k →
      ∃ σ : AddGroupTopologyLattice G, σ.IsHausdorff ∧ σ < τ) :
    HasPropertyP (k + 1) G ↔
      HasPropertyP k G ∧
        ∀ τ : AddGroupTopologyLattice G, τ.IsKMaximal k → τ.HasPropertyQ := by
  refine ⟨fun hPk1 ↦ ⟨hPk1.of_succ, fun τ hτk ↦ ⟨hτk.1, fun C hC hCH_lt ↦ ?_⟩⟩,
    fun ⟨hPk, hQ⟩ ↦ ?_⟩
  · rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀C⟩
    · obtain ⟨σ, hσH, hστ⟩ := h_not_min τ hτk
      exact ⟨σ, hσH, hστ, fun _ h ↦ h.elim⟩
    · obtain ⟨K, hK⟩ := Order.exists_isNonRefinableChainBetween (le_top : τ ≤ ⊤)
      obtain ⟨hK_fin, hK_card⟩ := hτk.2 K hK
      let D₀ : Set (AddGroupTopologyLattice G) := C ∪ K
      have hD₀_H : ∀ σ ∈ D₀, σ.IsHausdorff := fun σ hσ ↦
        hσ.elim (fun h ↦ (hCH_lt σ h).1) fun h ↦ hτk.1.mono (hK.2.2.1 h).1
      have hD₀_chain : IsChain (· ≤ ·) D₀ := by
        rintro x (hx | hx) y (hy | hy) -
        · exact hC.total hx hy
        · exact Or.inl ((hCH_lt x hx).2.le.trans (hK.2.2.1 hy).1)
        · exact Or.inr ((hCH_lt y hy).2.le.trans (hK.2.2.1 hx).1)
        · exact hK.isChain.total hx hy
      obtain ⟨M_sub, hM_max, hD₀_sub⟩ :=
        (hD₀_chain.preimage _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h).exists_maxChain
      let M : Set (AddGroupTopologyLattice G) := Subtype.val '' M_sub
      have hMH : ∀ σ ∈ M, σ.IsHausdorff := by rintro _ ⟨x, -, rfl⟩; exact x.2
      have hM_max' : IsMaxChain (· ≤ ·)
          (Subtype.val ⁻¹' M : Set {σ : AddGroupTopologyLattice G // σ.IsHausdorff}) := by
        rwa [preimage_image_eq M_sub Subtype.val_injective]
      have hD₀_M : D₀ ⊆ M := fun σ hσ ↦ ⟨⟨σ, hD₀_H σ hσ⟩, hD₀_sub hσ, rfl⟩
      have hM_iff := (isMaxChain_hausdorff_iff_isNonRefinableChain hMH).mp hM_max'
      have hτ_ex : ∃ τStar ∈ M, τStar.IsKMaximal (k + 1) := by
        by_cases hMinf : M.Infinite
        · exact hPk1 M hMH hM_max' hMinf
        · push Not at hMinf
          have hc₀M : c₀ ∈ M := hD₀_M (Or.inl hc₀C)
          let I : Set (AddGroupTopologyLattice G) := M ∩ Set.Icc c₀ ⊤
          have hI_nr : Order.IsNonRefinableChainBetween c₀ ⊤ I := by
            refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (le_top : c₀ ≤ ⊤)).mpr
              ⟨hM_iff.1.1.mono inter_subset_left, inter_subset_right,
                fun D hD hDIcc hID ↦ Subset.antisymm (fun d hdD ↦ ?_) hID⟩
            have hins : IsChain (· ≤ ·) (insert d M) := by
              refine hM_iff.1.1.insert fun x hxM _ ↦ ?_
              by_cases hc₀x : c₀ ≤ x
              · exact hD.total hdD (hID ⟨hxM, hc₀x, le_top⟩)
              · exact Or.inr (((hM_iff.1.1.total hxM hc₀M).resolve_right hc₀x).trans (hDIcc hdD).1)
            exact ⟨(Order.isNonRefinableChain_iff_insert.mp hM_iff.1).2 d
              ⟨c₀, hc₀M, (hDIcc hdD).1⟩ ⟨⊤, hM_iff.2.1, le_top⟩ hins, hDIcc hdD⟩
          have hI_fin : I.Finite := hMinf.subset inter_subset_left
          have hK_sub_I : K ⊆ I := fun x hxK ↦
            ⟨hD₀_M (Or.inr hxK), (hCH_lt c₀ hc₀C).2.le.trans (hK.2.2.1 hxK).1, (hK.2.2.1 hxK).2⟩
          have hc₀_not_K : c₀ ∉ K := fun hc₀K ↦ (hCH_lt c₀ hc₀C).2.not_ge (hK.2.2.1 hc₀K).1
          have hc₀I : c₀ ∈ I := ⟨hc₀M, le_rfl, le_top⟩
          have hcard_ge : (k + 1) + 1 ≤ I.ncard := by
            have hle := ncard_le_ncard (insert_subset hc₀I hK_sub_I) hI_fin
            rwa [ncard_insert_of_notMem hc₀_not_K hK_fin, hK_card] at hle
          obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hcard_ge
          have hex_I : ∀ (j : ℕ) {a : AddGroupTopologyLattice G} {J : Set _},
              J ⊆ I → Order.IsNonRefinableChainBetween a ⊤ J → J.Finite →
              J.ncard = (j + (k + 1)) + 1 → ∃ τStar ∈ I, τStar.IsKMaximal (k + 1) := by
            intro j
            induction j with
            | zero =>
              intro a J hJI hJ hJ_fin hJ_card
              refine ⟨a, hJI hJ.1, hMH a (hJI hJ.1).1, fun N hN ↦ ?_⟩
              obtain ⟨hN_fin, heq⟩ := (AddGroupTopologyLattice.hasJordanHolderChainCondition G)
                |>.finite_and_ncard_eq_of_finite hJ hN hJ_fin
              exact ⟨hN_fin, by omega⟩
            | succ j ih =>
              intro a J hJI hJ hJ_fin hJ_card
              have ha_lt : a < ⊤ := lt_of_le_of_ne le_top fun heq ↦ by
                subst heq
                rw [Order.isNonRefinableChainBetween_self_iff.mp hJ, ncard_singleton] at hJ_card
                omega
              obtain ⟨_, -, -, -, hJ', hJ'_fin, hJ'_card⟩ :=
                Order.peel_least_of_isNonRefinableChainBetween' ha_lt hJ hJ_fin
              exact ih (sdiff_subset.trans hJI) hJ' hJ'_fin (by omega)
          obtain ⟨τStar, hτStarI, hτStark1⟩ := hex_I m Subset.rfl hI_nr hI_fin (by omega)
          exact ⟨τStar, hτStarI.1, hτStark1⟩
      obtain ⟨τStar, hτStarM, hτStark1⟩ := hτ_ex
      have hτM : τ ∈ M := hD₀_M (Or.inr hK.1)
      have hτStar_lt_τ : τStar < τ := by
        by_contra hnot_lt
        have hτ_le_τStar : τ ≤ τStar :=
          (hM_iff.1.1.total hτM hτStarM).resolve_right fun hle ↦
            hnot_lt (lt_of_le_of_ne hle fun heq ↦ by
              subst heq
              obtain ⟨C₀, hC₀⟩ := Order.exists_isNonRefinableChainBetween (le_top : τStar ≤ ⊤)
              obtain ⟨_, h₁⟩ := hτk.2 C₀ hC₀
              obtain ⟨_, h₂⟩ := hτStark1.2 C₀ hC₀
              omega)
        obtain ⟨L₁, hL₁⟩ := Order.exists_isNonRefinableChainBetween hτ_le_τStar
        obtain ⟨L₂, hL₂⟩ := Order.exists_isNonRefinableChainBetween (le_top : τStar ≤ ⊤)
        obtain ⟨hU_fin, hU_card⟩ := hτk.2 (L₁ ∪ L₂) (Order.isNonRefinableChainBetween_union hL₁ hL₂)
        obtain ⟨_, hL₂_card⟩ := hτStark1.2 L₂ hL₂
        have hle_card := ncard_le_ncard (subset_union_right : L₂ ⊆ L₁ ∪ L₂) hU_fin
        omega
      refine ⟨τStar, hτStark1.1, hτStar_lt_τ, fun σ hσC ↦ ?_⟩
      have hσM : σ ∈ M := hD₀_M (Or.inl hσC)
      by_contra hnot_le
      have hτStar_lt_σ : τStar < σ :=
        lt_of_le_of_ne ((hM_iff.1.1.total hτStarM hσM).resolve_right hnot_le) fun h ↦ hnot_le h.ge
      obtain ⟨L₁, hL₁⟩ := Order.exists_isNonRefinableChainBetween hτStar_lt_σ.le
      obtain ⟨L₂, hL₂⟩ := Order.exists_isNonRefinableChainBetween (hCH_lt σ hσC).2.le
      obtain ⟨hU_fin, hU_card⟩ := hτStark1.2 ((L₁ ∪ L₂) ∪ K)
        (Order.isNonRefinableChainBetween_union (Order.isNonRefinableChainBetween_union hL₁ hL₂) hK)
      have hsub : insert τStar (insert σ K) ⊆ (L₁ ∪ L₂) ∪ K :=
        insert_subset (Or.inl (Or.inl hL₁.1))
          (insert_subset (Or.inl (Or.inr hL₂.1)) subset_union_right)
      have hσ_not_K : σ ∉ K := fun hσK ↦ (hCH_lt σ hσC).2.not_ge (hK.2.2.1 hσK).1
      have hτStar_not_ins : τStar ∉ insert σ K := by
        simp only [mem_insert_iff, not_or]
        exact ⟨hτStar_lt_σ.ne, fun hτStarK ↦ hτStar_lt_τ.not_ge (hK.2.2.1 hτStarK).1⟩
      have hle_card := ncard_le_ncard hsub hU_fin
      rw [ncard_insert_of_notMem hτStar_not_ins (hK_fin.insert σ),
        ncard_insert_of_notMem hσ_not_K hK_fin, hK_card] at hle_card
      omega
  · intro C hCH hCmax hCinf
    classical
    obtain ⟨τ, hτC, hτk⟩ := hPk C hCH hCmax hCinf
    have hC_iff := (isMaxChain_hausdorff_iff_isNonRefinableChain hCH).mp hCmax
    let C_lt : Set (AddGroupTopologyLattice G) := {σ ∈ C | σ < τ}
    obtain ⟨u, huH, hu_lt, hu_ub⟩ := (hQ τ hτk).2 C_lt (hC_iff.1.1.mono fun _ h ↦ h.1)
      fun σ hσ ↦ ⟨hCH σ hσ.1, hσ.2⟩
    have huC : u ∈ C := by
      have hins : IsChain (· ≤ ·) (insert u C) :=
        hC_iff.1.1.insert fun x hxC _ ↦ if hxτ : x < τ then Or.inr (hu_ub x ⟨hxC, hxτ⟩)
          else Or.inl (hu_lt.le.trans ((hC_iff.1.1.total hτC hxC).elim id
            fun h ↦ h.eq_or_lt.elim Eq.ge (False.elim ∘ hxτ)))
      by_cases hlow : ∀ d ∈ C, u ≤ d
      · exact hC_iff.2.2 u huH hlow
      · push Not at hlow
        obtain ⟨d₁, hd₁, hnot_le⟩ := hlow
        have hd₁_le : d₁ ≤ u :=
          (hins.total (mem_insert_of_mem u hd₁) (mem_insert u C)).resolve_right hnot_le
        exact (Order.isNonRefinableChain_iff_insert.mp hC_iff.1).2 u
          ⟨d₁, hd₁, hd₁_le⟩ ⟨τ, hτC, hu_lt.le⟩ hins
    have hcov : u ⋖ τ := by
      refine ⟨hu_lt, fun w huw hwτ ↦ ?_⟩
      have hins : IsChain (· ≤ ·) (insert w C) :=
        hC_iff.1.1.insert fun x hxC _ ↦
          if hxτ : x < τ then Or.inr ((hu_ub x ⟨hxC, hxτ⟩).trans huw.le)
          else Or.inl (hwτ.le.trans ((hC_iff.1.1.total hτC hxC).elim id
            fun h ↦ h.eq_or_lt.elim Eq.ge (False.elim ∘ hxτ)))
      have hwC : w ∈ C :=
        (Order.isNonRefinableChain_iff_insert.mp hC_iff.1).2 w
          ⟨u, huC, huw.le⟩ ⟨τ, hτC, hwτ.le⟩ hins
      exact huw.not_ge (hu_ub w ⟨hwC, hwτ⟩)
    exact ⟨u, huC, AddGroupTopologyLattice.isKMaximal_succ_of_covBy huH hcov hτk⟩

/-- Specialization of Lemma `\label{le0}` at `k = 0` for any infinite abelian group `G`. -/
theorem hasPropertyP_one_iff (G : Type*) [AddCommGroup G] [Infinite G] :
    HasPropertyP 1 G ↔
      HasPropertyP 0 G ∧
        ∀ τ : AddGroupTopologyLattice G, τ.IsKMaximal 0 → τ.HasPropertyQ := by
  refine hasPropertyP_succ_iff 0 fun τ hτ0 ↦ ?_
  rw [AddGroupTopologyLattice.isKMaximal_zero_iff.mp hτ0]
  exact ⟨OrderDual.toDual (Bohr.addGroupTopology G), Bohr.t2Space_addGroupTopology G,
    AddGroupTopologyLattice.bohr_lt_top_of_infinite G⟩

end AddGroup

end Papers.arxiv_2310_08269
