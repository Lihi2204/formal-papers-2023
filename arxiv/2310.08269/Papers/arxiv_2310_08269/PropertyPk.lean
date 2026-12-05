module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.Tightness
public import Papers.arxiv_2310_08269.KMaximal

import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Failure of Property $P_k$ ($k \ge 2$) for All Infinite Abelian Groups

This module formalizes the remaining results of Section 1 (lines 166–168) and Section 3
(lines 683–728) of Dekui Peng, *"On The Lattice of Group Topologies"* (`arXiv:2310.08269`),
proving that maximal group topologies are not first-countable, bounding the character under
Property Q by $|G|$, establishing the failure of Property $P_k$ for all $k \ge 2$ on every
infinite abelian group, and proving the pseudo-intersection number lower bound
$\mathfrak{p} \le \chi(G, \tau)$ on countably infinite abelian groups.

## Main declarations

- `GroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one`,
  `AddGroupTopologyLattice.bohr_le_of_isKMaximal_one`,
  `AddGroupTopologyLattice.not_tendsto_zero_of_isKMaximal_one`,
  `AddGroupTopologyLattice.not_firstCountableTopology_of_isKMaximal_one`: maximal Hausdorff group
  topologies refine the Bohr topology and are not first-countable (`\label{le1}`).
- `AddGroupTopologyLattice.spaceCharacter_le_mk_of_hasPropertyQ`,
  `AddGroupTopologyLattice.firstCountableTopology_of_hasPropertyQ_of_countable`,
  `AddGroup.hasPropertyP_two_iff`: character bound $\chi(G, \tau) \le |G|$ under Property Q
  (`\label{le2}`) and characterization of $P_2$ on countably infinite abelian groups.
- `AddGroupTopologyLattice.extendOpen`, `AddGroup.not_hasPropertyP_two`,
  `AddGroup.not_hasPropertyP_of_two_le`, `Group.not_hasPropertyP_two`,
  `Group.not_hasPropertyP_of_two_le`: open-subgroup topology extension and failure of $P_k$
  ($k \ge 2$) for all infinite abelian groups (`\label{Th1}`).
- `HasStrongFIP`, `IsPseudoIntersection`, `pseudoIntersectionNumber`,
  `AddGroupTopologyLattice.pseudoIntersectionNumber_le_spaceCharacter_of_isKMaximal_one`:
  pseudo-intersection number $\mathfrak{p}$ and lower bound $\mathfrak{p} \le \chi(G, \tau)$
  for maximal topologies on countably infinite abelian groups (Section 3 Remark).

## Source correspondence

In `lattice.tex`:

- Lemma `\label{le1}` (Section 3, lines 683–689):
  `GroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one`,
  `AddGroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one`,
  `AddGroupTopologyLattice.bohr_le_of_isKMaximal_one`,
  `AddGroupTopologyLattice.not_tendsto_zero_of_isKMaximal_one`,
  `AddGroupTopologyLattice.not_firstCountableTopology_of_isKMaximal_one`.
- Lemma `\label{le2}` (Section 3, lines 691–703):
  `AddGroupTopologyLattice.spaceCharacter_le_mk_of_hasPropertyQ`,
  `AddGroupTopologyLattice.firstCountableTopology_of_hasPropertyQ_of_countable`.
- Theorem `\label{Th1}` (Section 1, lines 166–168; Section 3, lines 705–707):
  `AddGroupTopologyLattice.extendOpen`, `AddGroup.not_hasPropertyP_two`,
  `AddGroup.not_hasPropertyP_of_two_le`, `Group.not_hasPropertyP_two`,
  `Group.not_hasPropertyP_of_two_le`.
- Remark on $\mathfrak{p}$ and $\chi(G, \tau)$ (Section 3, lines 709–728): `HasStrongFIP`,
  `IsPseudoIntersection`, `pseudoIntersectionNumber`,
  `AddGroupTopologyLattice.pseudoIntersectionNumber_le_spaceCharacter_of_isKMaximal_one`.
-/

@[expose] public section

noncomputable section

open Cardinal Filter Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2310_08269

/-! ### Lemma `le1`: Maximal Topologies Refine Precompact Topologies and Are Not First-Countable -/

namespace GroupTopologyLattice

/-- Every maximal Hausdorff group topology (`IsKMaximal 1`) on a group `G` refines every
precompact group topology on `G` (`lattice.tex`, Section 3, proof of Lemma `\label{le1}`). -/
theorem le_of_isPrecompact_of_isKMaximal_one {G : Type*} [Group G]
    {σ τ : GroupTopologyLattice G}
    (hpre : @TopologicalGroup.IsPrecompact G _ σ.toTopSpace σ.isTopologicalGroup_toTopSpace)
    (hτ : τ.IsKMaximal 1) : σ ≤ τ := by
  by_contra hnot_le
  obtain ⟨hτH, hcov⟩ := isKMaximal_one_iff.mp hτ
  have hsup_top : σ ⊔ τ = ⊤ :=
    (hcov.wcovBy.eq_or_eq le_sup_right le_top).resolve_left fun heq ↦
      hnot_le (le_sup_left.trans heq.le)
  have h1_nhds : ({(1 : G)} : Set G) ∈ (σ ⊔ τ).nhds 1 := by
    rw [hsup_top, nhds_def, top_toTopSpace]
    let _ : TopologicalSpace G := ⊥
    have _ : DiscreteTopology G := ⟨rfl⟩
    exact (isOpen_discrete {(1 : G)}).mem_nhds rfl
  obtain ⟨_, ⟨U, hU, V, hV, rfl⟩, hUV⟩ :=
    (hasBasis_sup (σ.nhds 1).basis_sets (τ.nhds 1).basis_sets).mem_iff.mp h1_nhds
  obtain ⟨U₁, hU₁, hU₁_inv_mul⟩ : ∃ U₁ ∈ σ.nhds 1, U₁⁻¹ * U₁ ⊆ U := by
    let _ : TopologicalSpace G := σ.toTopSpace
    have _ : IsTopologicalGroup G := σ.isTopologicalGroup_toTopSpace
    have hU' : U ∈ 𝓝 (1 : G) := hU
    have hcont : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
      (continuous_fst.inv.mul continuous_snd).continuousAt (by simpa using hU')
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hcont
    obtain ⟨U₁, hU₁, hsub⟩ := hcont
    exact ⟨U₁, hU₁, by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simpa using hsub (mk_mem_prod (Set.inv_mem_inv.mpr ha) hb)⟩
  obtain ⟨W, hW, hW_inv_mul⟩ : ∃ W ∈ τ.nhds 1, W⁻¹ * W ⊆ V := by
    let _ : TopologicalSpace G := τ.toTopSpace
    have _ : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
    have hV' : V ∈ 𝓝 (1 : G) := hV
    have hcont : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' V ∈ 𝓝 ((1 : G), (1 : G)) :=
      (continuous_fst.inv.mul continuous_snd).continuousAt (by simpa using hV')
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hcont
    obtain ⟨W, hW, hsub⟩ := hcont
    exact ⟨W, hW, by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simpa using hsub (mk_mem_prod (Set.inv_mem_inv.mpr ha) hb)⟩
  obtain ⟨F, hF⟩ := hpre.exists_finset_cover U₁ hU₁
  have hsubsing : ∀ x : G, Set.Subsingleton ((x • U₁) ∩ W) := by
    intro x z₁ hz₁ z₂ hz₂
    obtain ⟨⟨u₁, hu₁, rfl⟩, hz₁W⟩ := hz₁
    obtain ⟨⟨u₂, hu₂, rfl⟩, hz₂W⟩ := hz₂
    dsimp only at hz₁W hz₂W ⊢
    have hprod_U : u₁⁻¹ * u₂ ∈ U := hU₁_inv_mul (mul_mem_mul (Set.inv_mem_inv.mpr hu₁) hu₂)
    have hprod_eq : (x • u₁)⁻¹ * (x • u₂) = u₁⁻¹ * u₂ := by
      simp [smul_eq_mul, mul_inv_rev, mul_assoc]
    have hprod_V : u₁⁻¹ * u₂ ∈ V :=
      hprod_eq ▸ hW_inv_mul (mul_mem_mul (Set.inv_mem_inv.mpr hz₁W) hz₂W)
    have h_one : u₁⁻¹ * u₂ = 1 := Set.mem_singleton_iff.mp (hUV ⟨hprod_U, hprod_V⟩)
    rw [smul_eq_mul, smul_eq_mul, eq_of_inv_mul_eq_one h_one]
  have hW_fin : W.Finite := by
    rw [show W = ⋃ x ∈ F, ((x • U₁) ∩ W) by rw [← Set.iUnion₂_inter, hF, univ_inter]]
    exact F.finite_toSet.biUnion fun x _ ↦ (hsubsing x).finite
  exact hcov.ne (eq_top_of_finite_nhds_one hτH hW hW_fin)

end GroupTopologyLattice

namespace AddGroupTopologyLattice

/-- Additive counterpart of `GroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one`: every
maximal Hausdorff additive group topology refines every precompact additive group topology. -/
theorem le_of_isPrecompact_of_isKMaximal_one {G : Type*} [AddGroup G]
    {σ τ : AddGroupTopologyLattice G}
    (hpre : @TopologicalAddGroup.IsPrecompact G _ σ.toTopSpace σ.isTopologicalAddGroup_toTopSpace)
    (hτ : τ.IsKMaximal 1) : σ ≤ τ := by
  let e := GroupTopology.mulAddLatticeOrderIso G
  have hpre' : @TopologicalGroup.IsPrecompact (Multiplicative G) _
      (e.symm σ).toTopSpace (e.symm σ).isTopologicalGroup_toTopSpace := by
    have ht_eq : (e.symm σ).toTopSpace = σ.toTopSpace := @induced_id G σ.toTopSpace
    let _ : TopologicalSpace (Multiplicative G) := (e.symm σ).toTopSpace
    refine ⟨fun U hU ↦ ?_⟩
    have hU' : U ∈ @_root_.nhds G σ.toTopSpace 0 := ht_eq ▸ hU
    obtain ⟨F, hF⟩ := hpre.exists_finset_cover U hU'
    refine ⟨F.map ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩, ?_⟩
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Set.mem_iUnion, exists_prop,
      exists_exists_and_eq_and, Set.mem_univ, iff_true]
    let U' : Set G := U
    have hx : Multiplicative.toAdd x ∈ (⋃ g ∈ F, g +ᵥ U') := hF.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hg, u, hu, hgu⟩
    refine ⟨g, hg, Multiplicative.ofAdd u, hu, ?_⟩
    change Multiplicative.ofAdd g * Multiplicative.ofAdd u = x
    dsimp only [vadd_eq_add] at hgu
    rw [← ofAdd_add, hgu, ofAdd_toAdd]
  have hle := GroupTopologyLattice.le_of_isPrecompact_of_isKMaximal_one
    (σ := e.symm σ) (τ := e.symm τ) hpre'
    ((GroupTopologyLattice.mulAddLatticeOrderIso_symm_isKMaximal_iff 1 τ).mpr hτ)
  simpa using e.map_rel_iff.mpr hle

/-- Every maximal Hausdorff additive group topology (`IsKMaximal 1`) on an abelian group `G`
refines the Bohr topology `Bohr.addGroupTopology G`. -/
theorem bohr_le_of_isKMaximal_one {G : Type*} [AddCommGroup G]
    {τ : AddGroupTopologyLattice G} (hτ : τ.IsKMaximal 1) :
    OrderDual.toDual (Bohr.addGroupTopology G) ≤ τ := by
  have hpre : @TopologicalAddGroup.IsPrecompact G _ (Bohr.addGroupTopology G).toTopologicalSpace
      (Bohr.addGroupTopology G).toIsTopologicalAddGroup := by
    let _ : TopologicalSpace G := (Bohr.addGroupTopology G).toTopologicalSpace
    have _ : IsTopologicalAddGroup G := (Bohr.addGroupTopology G).toIsTopologicalAddGroup
    exact TopologicalAddGroup.IsPrecompact.of_isInducing (Bohr.toBohr (G := G)) ⟨rfl⟩
      Bohr.instIsPrecompact
  exact le_of_isPrecompact_of_isKMaximal_one hpre hτ

/-- In any maximal Hausdorff additive group topology (`IsKMaximal 1`) on an abelian group `G`,
every sequence converging to `0` is eventually `0`. -/
theorem not_tendsto_zero_of_isKMaximal_one {G : Type*} [AddCommGroup G]
    {τ : AddGroupTopologyLattice G} (hτ : τ.IsKMaximal 1) {x : ℕ → G}
    (hx_ne : ∀ n : ℕ, x n ≠ 0) :
    ¬ Filter.Tendsto x Filter.atTop (τ.nhds 0) := by
  intro hlim
  let β : AddGroupTopologyLattice G := OrderDual.toDual (Bohr.addGroupTopology G)
  have hbohr_lim : Filter.Tendsto x Filter.atTop (β.nhds 0) :=
    hlim.mono_right (le_iff_nhds_zero.mp (bohr_le_of_isKMaximal_one hτ))
  have hbohr_lim' : Filter.Tendsto (fun n ↦ Bohr.toBohr (x n)) Filter.atTop (𝓝 (0 : Bohr G)) := by
    rw [nhds_def, toTopSpace_def] at hbohr_lim
    change Filter.Tendsto x Filter.atTop
      (@_root_.nhds G (TopologicalSpace.induced (Bohr.toBohr (G := G)) inferInstance) 0)
      at hbohr_lim
    rw [nhds_induced, Filter.tendsto_comap_iff, map_zero] at hbohr_lim
    exact hbohr_lim
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Bohr.eventually_eq_zero_of_tendsto_zero hbohr_lim')
  exact hx_ne N (hN N le_rfl)

/-- **Lemma `\label{le1}`**: No maximal Hausdorff additive group topology (`IsKMaximal 1`) on an
abelian group `G` is first-countable. -/
theorem not_firstCountableTopology_of_isKMaximal_one {G : Type*} [AddCommGroup G]
    {τ : AddGroupTopologyLattice G} (hτ : τ.IsKMaximal 1) :
    ¬ @FirstCountableTopology G τ.toTopSpace := by
  intro hfc
  obtain ⟨_, hcov⟩ := isKMaximal_one_iff.mp hτ
  let _ : TopologicalSpace G := τ.toTopSpace
  have _ : FirstCountableTopology G := hfc
  obtain ⟨U, hU⟩ := (𝓝 (0 : G)).exists_antitone_basis
  have hnonempty_diff : ∀ n : ℕ, ∃ y ∈ U n, y ≠ (0 : G) := fun n ↦ by
    by_contra! hsub
    have h0_nhds : ({(0 : G)} : Set G) ∈ τ.nhds 0 :=
      Filter.mem_of_superset (hU.mem n) fun y hy ↦ Set.mem_singleton_iff.mpr (hsub y hy)
    exact hcov.ne (eq_top_of_finite_nhds_zero hτ.1 h0_nhds (Set.finite_singleton 0))
  choose y hyU hy_ne using hnonempty_diff
  have hy_lim : Filter.Tendsto y Filter.atTop (τ.nhds 0) :=
    hU.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
      Filter.eventually_atTop.mpr ⟨n, fun m hmn ↦ hU.antitone hmn (hyU m)⟩
  exact not_tendsto_zero_of_isKMaximal_one hτ hy_ne hy_lim

end AddGroupTopologyLattice

/-! ### Lemma `le2`: Character Bound $\chi(G, \tau) \le |G|$ Under Property Q -/

namespace AddGroupTopologyLattice

universe u

private lemma spaceCharacter_iSup_le {G : Type u} [AddCommGroup G]
    {ι : Type u} (f : ι → AddGroupTopologyLattice G) {μ : Cardinal.{u}}
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hι : #ι ≤ μ)
    (hf : ∀ i : ι, @TopologicalSpace.spaceCharacter G (f i).toTopSpace ≤ μ) :
    @TopologicalSpace.spaceCharacter G (⨆ i, f i).toTopSpace ≤ μ := by
  have h_open_base : ∀ i : ι, ∃ ℬ : Set (Set G),
      (ℬ ⊆ @TopologicalSpace.openNhds G (f i).toTopSpace 0 ∧
        ∀ U ∈ @TopologicalSpace.openNhds G (f i).toTopSpace 0, ∃ B ∈ ℬ, B ⊆ U) ∧
      #ℬ ≤ μ := fun i ↦ by
    let _ : TopologicalSpace G := (f i).toTopSpace
    have _ : IsTopologicalAddGroup G := (f i).isTopologicalAddGroup_toTopSpace
    obtain ⟨ℬ, hℬ, hcard⟩ := TopologicalSpace.exists_eq_pointCharacter (0 : G)
    rw [← TopologicalAddGroup.spaceCharacter_eq_pointCharacter_zero] at hcard
    exact ⟨ℬ, hℬ, hcard.trans_le (hf i)⟩
  choose ℬ hℬ_base hℬ_card using h_open_base
  let _ : TopologicalSpace G := (⨆ i, f i).toTopSpace
  have _ : IsTopologicalAddGroup G := (⨆ i, f i).isTopologicalAddGroup_toTopSpace
  rw [TopologicalAddGroup.spaceCharacter_eq_pointCharacter_zero G]
  let α : Type u := Σ i : ι, ↥(ℬ i)
  let B : List α → Set G := fun L ↦ L.foldr (fun p acc ↦ p.2.1 ∩ acc) Set.univ
  have hB_open_zero : ∀ L : List α, _root_.IsOpen (B L) ∧ (0 : G) ∈ B L := fun L ↦ by
    induction L with
    | nil => exact ⟨isOpen_univ, Set.mem_univ _⟩
    | cons p L ih =>
      have hle_p : (⨆ i, f i).toTopSpace ≤ (f p.1).toTopSpace :=
        le_iff_toTopSpace.mp (le_iSup f p.1)
      exact ⟨(hle_p _ ((hℬ_base p.1).1 p.2.2).1).inter ih.1,
        ((hℬ_base p.1).1 p.2.2).2, ih.2⟩
  have hB_is_base : ∀ S ∈ TopologicalSpace.openNhds (0 : G), ∃ V ∈ Set.range B, V ⊆ S := by
    rintro S ⟨hSo, h0S⟩
    have h_iSup_top : (⨆ i, f i).toTopSpace = ⨅ i : ι, (f i).toTopSpace := by
      change (OrderDual.ofDual (⨆ i, f i)).toTopologicalSpace = _
      have hofDual : OrderDual.ofDual (⨆ i, f i) = ⨅ i, OrderDual.ofDual (f i) := rfl
      rw [hofDual, AddGroupTopology.toTopologicalSpace_iInf]
      rfl
    have hS_nhds : S ∈ @_root_.nhds G (⨅ i : ι, (f i).toTopSpace) 0 := by
      rw [← h_iSup_top]
      exact hSo.mem_nhds h0S
    rw [nhds_iInf] at hS_nhds
    refine Filter.iInf_sets_induct hS_nhds ⟨B [], ⟨[], rfl⟩, Set.Subset.rfl⟩ ?_
    rintro i S₁ S₂ hS₁ ⟨_, ⟨L₂, rfl⟩, hL₂⟩
    rcases (@mem_nhds_iff G (f i).toTopSpace 0 S₁).mp hS₁ with ⟨O, hOS₁, hOo, h0O⟩
    obtain ⟨U, hUℬ, hUO⟩ := (hℬ_base i).2 O ⟨hOo, h0O⟩
    exact ⟨B (⟨i, ⟨U, hUℬ⟩⟩ :: L₂), ⟨⟨i, ⟨U, hUℬ⟩⟩ :: L₂, rfl⟩,
      Set.inter_subset_inter (hUO.trans hOS₁) hL₂⟩
  have hchar_le := TopologicalSpace.pointCharacter_le_of_isBase
    (by rintro _ ⟨L, rfl⟩; exact hB_open_zero L) hB_is_base
  have hα_card : #α ≤ μ := by
    have hex_emb : ∀ i : ι, Nonempty (↥(ℬ i) ↪ ULift.{u} μ.out) := fun i ↦
      (Cardinal.le_def (α := ↥(ℬ i)) (β := ULift.{u} μ.out)).mp ((hℬ_card i).trans (by simp))
    let emb : ∀ i : ι, ↥(ℬ i) ↪ ULift.{u} μ.out := fun i ↦ (hex_emb i).some
    let F : α ↪ ι × ULift.{u} μ.out :=
      ⟨fun p ↦ ⟨p.1, emb p.1 p.2⟩, fun a b h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        cases a with | mk i₁ x₁ =>
        cases b with | mk i₂ x₂ =>
        subst h1
        exact congrArg (Sigma.mk i₁) ((emb i₁).injective h2)⟩
    calc #α ≤ #(ι × ULift.{u} μ.out) := Cardinal.mk_le_of_injective F.2
      _ = #ι * μ := by simp
      _ ≤ μ * μ := mul_le_mul' hι le_rfl
      _ = μ := Cardinal.mul_eq_self hμ_inf
  calc TopologicalSpace.pointCharacter (0 : G) ≤ #(Set.range B) := hchar_le
    _ ≤ #(List α) := Cardinal.mk_range_le
    _ ≤ max Cardinal.aleph0 #α := Cardinal.mk_list_le_max α
    _ ≤ μ := max_le hμ_inf hα_card

private lemma card_Iic_toType_lt {κ : Cardinal.{u}} (hκ_inf : Cardinal.aleph0 ≤ κ)
    (β : κ.ord.ToType) :
    #{α : κ.ord.ToType // α ≤ β} < κ := by
  have hIio_lt : #(Set.Iio β : Set κ.ord.ToType) < κ := by
    have h1 := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rwa [Cardinal.mk_ord_toType] at h1
  have hIic_le : #(Set.Iic β : Set κ.ord.ToType) ≤ #(Set.Iio β : Set κ.ord.ToType) + 1 := by
    rw [← Set.insert_Iio]
    exact Cardinal.mk_insert_le
  exact hIic_le.trans_lt (Cardinal.add_one_lt_of_lt hκ_inf hIio_lt)

private def initSegSup {L : Type*} [CompleteLattice L] {γ : Type*} [Preorder γ]
    (a : L) (g : γ → L) (β : γ) : L :=
  a ⊔ ⨆ (α : γ) (_ : α ≤ β), g α

private lemma initSegSup_mono {L : Type*} [CompleteLattice L] {γ : Type*} [Preorder γ]
    (a : L) (g : γ → L) : Monotone (initSegSup a g) := fun _ β₂ hβ ↦
  sup_le_sup_left (iSup₂_le fun α hα ↦
    le_iSup₂ (f := fun x (_ : x ≤ β₂) ↦ g x) α (hα.trans hβ)) a

private lemma initSegSup_le {L : Type*} [CompleteLattice L] {γ : Type*} [Preorder γ]
    {a c : L} {g : γ → L} (ha : a ≤ c) (hg : ∀ α, g α ≤ c) (β : γ) :
    initSegSup a g β ≤ c :=
  sup_le ha (iSup₂_le fun α _ ↦ hg α)

private lemma le_initSegSup_self {L : Type*} [CompleteLattice L] {γ : Type*} [Preorder γ]
    (a : L) (g : γ → L) (α : γ) :
    g α ≤ initSegSup a g α :=
  (le_iSup₂ (f := fun x (_ : x ≤ α) ↦ g x) α le_rfl).trans le_sup_right

private lemma initSegSup_eq_iSup_option {L : Type*} [CompleteLattice L] {γ : Type*} [Preorder γ]
    (a : L) (g : γ → L) (β : γ) :
    initSegSup a g β = ⨆ j : Option {α : γ // α ≤ β}, Option.elim j a (fun α ↦ g α.1) := by
  refine le_antisymm
    (sup_le (le_iSup (fun j : Option {α : γ // α ≤ β} ↦ Option.elim j a (fun α ↦ g α.1)) none)
      (iSup₂_le fun α hα ↦
        le_iSup (fun j : Option {α : γ // α ≤ β} ↦ Option.elim j a (fun α ↦ g α.1))
          (some ⟨α, hα⟩)))
    (iSup_le fun j ↦ ?_)
  cases j with
  | none => exact le_sup_left
  | some α => exact (le_iSup₂ (f := fun α _ ↦ g α) α.1 α.2).trans le_sup_right

private lemma spaceCharacter_le_of_eq_iSup {G : Type u} [AddCommGroup G]
    {τ : AddGroupTopologyLattice G} {ι : Type u} (f : ι → AddGroupTopologyLattice G)
    (heq : τ = ⨆ j : ι, f j) {μ : Cardinal.{u}}
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hι : #ι ≤ μ)
    (hf : ∀ j : ι, @TopologicalSpace.spaceCharacter G (f j).toTopSpace ≤ μ) :
    @TopologicalSpace.spaceCharacter G τ.toTopSpace ≤ μ :=
  (congrArg (fun t : AddGroupTopologyLattice G ↦ @TopologicalSpace.spaceCharacter G t.toTopSpace)
    heq).trans_le (spaceCharacter_iSup_le f hμ_inf hι hf)

private lemma initSegSup_lt {G : Type u} [AddCommGroup G] [Infinite G]
    {τ σ : AddGroupTopologyLattice G} {κ : Cardinal.{u}}
    (hκ : κ = @TopologicalSpace.spaceCharacter G τ.toTopSpace) (hgt : #G < κ)
    (ρ : κ.ord.ToType → AddGroupTopologyLattice G)
    (hσ_le : σ ≤ τ) (hρ_le : ∀ α, ρ α ≤ τ)
    (hσ_char : @TopologicalSpace.spaceCharacter G σ.toTopSpace ≤ #G)
    (hρ_fc : ∀ α, @FirstCountableTopology G (ρ α).toTopSpace)
    (β : κ.ord.ToType) :
    initSegSup σ ρ β < τ := by
  have hG_inf : Cardinal.aleph0 ≤ #G := Cardinal.aleph0_le_mk G
  have hκ_inf : Cardinal.aleph0 ≤ κ := hG_inf.trans hgt.le
  refine lt_of_le_of_ne (initSegSup_le hσ_le hρ_le β) fun heq ↦ ?_
  let ι : Type u := Option {α : κ.ord.ToType // α ≤ β}
  let f : ι → AddGroupTopologyLattice G := fun j ↦ Option.elim j σ (fun α ↦ ρ α.1)
  have heq' : τ = ⨆ j : ι, f j := heq.symm.trans (initSegSup_eq_iSup_option σ ρ β)
  have hsub_card : #{α : κ.ord.ToType // α ≤ β} < κ := card_Iic_toType_lt hκ_inf β
  let μ : Cardinal.{u} := max #G #{α : κ.ord.ToType // α ≤ β}
  have hμ_lt : μ < κ := max_lt hgt hsub_card
  have hμ_inf : Cardinal.aleph0 ≤ μ := hG_inf.trans (le_max_left _ _)
  have hι_le : #ι ≤ μ := by
    rw [Cardinal.mk_option]
    calc #{α : κ.ord.ToType // α ≤ β} + (1 : Cardinal.{u}) ≤ μ + (1 : Cardinal.{u}) :=
          add_le_add_left (le_max_right #G #{α : κ.ord.ToType // α ≤ β}) (1 : Cardinal.{u})
      _ = max μ (1 : Cardinal.{u}) := Cardinal.add_eq_max hμ_inf
      _ = μ := max_eq_left (Cardinal.one_lt_aleph0.le.trans hμ_inf)
  have hf_le : ∀ j : ι, @TopologicalSpace.spaceCharacter G (f j).toTopSpace ≤ μ := fun j ↦ by
    cases j with
    | none => exact hσ_char.trans (le_max_left _ _)
    | some α =>
      change @TopologicalSpace.spaceCharacter G (ρ α.1).toTopSpace ≤ μ
      let _ : TopologicalSpace G := (ρ α.1).toTopSpace
      have _ : IsTopologicalAddGroup G := (ρ α.1).isTopologicalAddGroup_toTopSpace
      exact (TopologicalAddGroup.firstCountableTopology_iff_spaceCharacter_le_aleph0.mp
        (hρ_fc α.1)).trans hμ_inf
  have hchar_le : κ ≤ μ :=
    hκ.trans_le (spaceCharacter_le_of_eq_iSup f heq' hμ_inf hι_le hf_le)
  exact hμ_lt.not_ge hchar_le

/-- **Lemma `\label{le2}` (part 1)**: For every Hausdorff additive group topology `τ` with
Property Q on an infinite abelian group `G`, $\chi(G, \tau) \le |G|$. -/
theorem spaceCharacter_le_mk_of_hasPropertyQ {G : Type u} [AddCommGroup G] [Infinite G]
    {τ : AddGroupTopologyLattice G} (hQ : τ.HasPropertyQ) :
    @TopologicalSpace.spaceCharacter G τ.toTopSpace ≤ #G := by
  by_contra! hgt
  obtain ⟨σ₀, hσ₀_le_alg, hσ₀_t2, hσ₀_char⟩ :=
    AddGroupTopology.exists_t2_ge_spaceCharacter_le_mk (OrderDual.ofDual τ) hQ.1
  let σ : AddGroupTopologyLattice G := OrderDual.toDual σ₀
  obtain ⟨ℬ, hℬ_base_all, hℬ_card0⟩ := @TopologicalSpace.exists_eq_pointCharacter G τ.toTopSpace 0
  have hℬ_card : #ℬ = @TopologicalSpace.spaceCharacter G τ.toTopSpace := by
    rw [hℬ_card0]
    let _ : TopologicalSpace G := τ.toTopSpace
    have _ : IsTopologicalAddGroup G := τ.isTopologicalAddGroup_toTopSpace
    exact (TopologicalAddGroup.spaceCharacter_eq_pointCharacter_zero G).symm
  have hord_eq : #((@TopologicalSpace.spaceCharacter G τ.toTopSpace).ord.ToType) = #ℬ := by
    rw [hℬ_card]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp hord_eq
  have h_fc_each : ∀ α : (@TopologicalSpace.spaceCharacter G τ.toTopSpace).ord.ToType,
      ∃ ρ : AddGroupTopologyLattice G,
        ρ ≤ τ ∧ @FirstCountableTopology G ρ.toTopSpace ∧ (e α).1 ∈ ρ.nhds 0 := fun α ↦ by
    have hU_nhds : (e α).1 ∈ @_root_.nhds G (OrderDual.ofDual τ).toTopologicalSpace 0 :=
      @IsOpen.mem_nhds G (OrderDual.ofDual τ).toTopologicalSpace _ _
        (hℬ_base_all.1 (e α).2).1 (hℬ_base_all.1 (e α).2).2
    obtain ⟨ρ₀, hρ₀_le, hρ₀_fc, hρ₀_U⟩ :=
      AddGroupTopology.exists_firstCountable_ge_mem_nhds (OrderDual.ofDual τ) hU_nhds
    exact ⟨OrderDual.toDual ρ₀, hρ₀_le, hρ₀_fc, hρ₀_U⟩
  obtain ⟨ρ, hρ⟩ := Classical.axiomOfChoice h_fc_each
  let τChain := initSegSup σ ρ
  have hτChain_mono : Monotone τChain := initSegSup_mono σ ρ
  have hτChain_lt : ∀ β, τChain β < τ :=
    initSegSup_lt rfl hgt ρ hσ₀_le_alg (fun α ↦ (hρ α).1) hσ₀_char (fun α ↦ (hρ α).2.1)
  obtain ⟨u, _, hu_lt, hu_ub⟩ := hQ.2 (Set.range τChain)
    (hτChain_mono.isChain_range)
    (by
      rintro _ ⟨β, rfl⟩
      exact ⟨(show σ.IsHausdorff from hσ₀_t2).mono le_sup_left, hτChain_lt β⟩)
  have hτ_le_u : τ ≤ u := by
    refine le_iff_nhds_zero.mpr fun W hW ↦ ?_
    let _ : TopologicalSpace G := τ.toTopSpace
    rcases mem_nhds_iff.mp hW with ⟨O, hOW, hOo, h0O⟩
    obtain ⟨B, hBℬ, hBO⟩ := hℬ_base_all.2 O ⟨hOo, h0O⟩
    let α := e.symm ⟨B, hBℬ⟩
    have hB_eq : (e α).1 = B := congrArg Subtype.val (e.apply_symm_apply ⟨B, hBℬ⟩)
    have hB_nhds_ρα : B ∈ (ρ α).nhds 0 := hB_eq ▸ (hρ α).2.2
    have hρα_le_u : ρ α ≤ u :=
      (le_initSegSup_self σ ρ α).trans (hu_ub (τChain α) ⟨α, rfl⟩)
    exact Filter.mem_of_superset (le_iff_nhds_zero.mp hρα_le_u hB_nhds_ρα) (hBO.trans hOW)
  exact hu_lt.not_ge hτ_le_u

/-- **Lemma `\label{le2}` (part 2)**: Every Hausdorff additive group topology `τ` with Property Q
on a countably infinite abelian group `G` is first-countable. -/
theorem firstCountableTopology_of_hasPropertyQ_of_countable {G : Type*} [AddCommGroup G]
    [Infinite G] [Countable G] {τ : AddGroupTopologyLattice G} (hQ : τ.HasPropertyQ) :
    @FirstCountableTopology G τ.toTopSpace := by
  let _ : TopologicalSpace G := τ.toTopSpace
  exact TopologicalSpace.firstCountableTopology_iff_spaceCharacter_le_aleph0.mpr
    ((spaceCharacter_le_mk_of_hasPropertyQ hQ).trans Cardinal.mk_le_aleph0)

end AddGroupTopologyLattice

namespace AddGroup

/-- Specialization of Lemma `\label{le0}` at `k = 1` for any countably infinite abelian group `G`.
-/
theorem hasPropertyP_two_iff (G : Type*) [AddCommGroup G] [Infinite G] [Countable G] :
    HasPropertyP 2 G ↔
      HasPropertyP 1 G ∧
        ∀ τ : AddGroupTopologyLattice G, τ.IsKMaximal 1 → τ.HasPropertyQ := by
  refine hasPropertyP_succ_iff 1 fun τ hτ1 ↦ ?_
  obtain ⟨σ₀, hσ₀_le, hσ₀_t2, hσ₀_fc⟩ :=
    AddGroupTopology.exists_t2_firstCountable_ge_of_countable (OrderDual.ofDual τ) hτ1.1
  let σ : AddGroupTopologyLattice G := OrderDual.toDual σ₀
  refine ⟨σ, hσ₀_t2, lt_of_le_of_ne hσ₀_le fun heq ↦ ?_⟩
  have hfc_τ : @FirstCountableTopology G τ.toTopSpace := by
    rw [← heq]
    exact hσ₀_fc
  exact AddGroupTopologyLattice.not_firstCountableTopology_of_isKMaximal_one hτ1 hfc_τ

end AddGroup

/-! ### Theorem `Th1`: Open-Subgroup Topology Extension and Failure of $P_k$ ($k \ge 2$) -/

namespace AddGroupTopologyLattice

section ExtendOpen

variable {H : Type*} [AddCommGroup H] (G : AddSubgroup H)

/-- Open zero-neighborhood basis in `H` generated by open zero-neighborhoods of `l` on `G`. -/
def extendOpenBasis (l : AddGroupTopologyLattice G) : Set (Set H) :=
  (fun U : Set G ↦ ((↑) : G → H) '' U) '' {U : Set G | l.IsOpen U ∧ (0 : G) ∈ U}

/-- `extendOpenBasis G l` satisfies Pontryagin's conditions on `H`. -/
theorem isPontryaginBasis_extendOpenBasis (l : AddGroupTopologyLattice G) :
    IsPontryaginBasis (extendOpenBasis G l) := by
  let _ : TopologicalSpace G := l.toTopSpace
  have _ : IsTopologicalAddGroup G := l.isTopologicalAddGroup_toTopSpace
  refine ⟨⟨((↑) : G → H) '' Set.univ, Set.univ, ⟨isOpen_univ, mem_univ _⟩, rfl⟩,
      by rintro _ ⟨U, ⟨_, h0⟩, rfl⟩; exact ⟨0, h0, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨U, ⟨hUo, h0U⟩, rfl⟩
    have hcont : (fun p : G × G ↦ p.1 + p.2) ⁻¹' U ∈ 𝓝 ((0 : G), (0 : G)) :=
      continuous_add.continuousAt (by simpa using hUo.mem_nhds h0U)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hcont
    obtain ⟨V₀, hV₀, hV₀_add⟩ := hcont
    refine ⟨((↑) : G → H) '' interior V₀,
      ⟨interior V₀, ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr hV₀⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, hV₀_add (mk_mem_prod (interior_subset ha) (interior_subset hb)), rfl⟩
  · rintro _ ⟨U, ⟨hUo, h0U⟩, rfl⟩
    refine ⟨((↑) : G → H) '' interior (-U),
      ⟨interior (-U), ⟨isOpen_interior,
        mem_interior_iff_mem_nhds.mpr (neg_mem_nhds_zero G (hUo.mem_nhds h0U))⟩, rfl⟩, ?_⟩
    rintro x hx
    rw [Set.mem_neg] at hx
    rcases hx with ⟨a, ha, hax⟩
    refine ⟨-a, by simpa using (interior_subset ha : a ∈ -U), ?_⟩
    rw [AddSubgroup.coe_neg, hax, neg_neg]
  · rintro _ ⟨U, ⟨hUo, _⟩, rfl⟩ x ⟨u, huU, rfl⟩
    have hV₀ : (fun v : G ↦ u + v) ⁻¹' U ∈ 𝓝 (0 : G) :=
      (continuous_const.add continuous_id).continuousAt (by simpa using hUo.mem_nhds huU)
    refine ⟨((↑) : G → H) '' interior ((fun v : G ↦ u + v) ⁻¹' U),
      ⟨interior ((fun v : G ↦ u + v) ⁻¹' U),
        ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr hV₀⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hv' : v ∈ (fun v : G ↦ u + v) ⁻¹' U := interior_subset hv
    exact ⟨u + v, hv', rfl⟩
  · rintro _ ⟨U, ⟨hUo, h0U⟩, rfl⟩ x
    refine ⟨((↑) : G → H) '' U, ⟨U, ⟨hUo, h0U⟩, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simpa [add_sub_cancel_right] using (⟨v, hv, rfl⟩ : ((v : G) : H) ∈ ((↑) : G → H) '' U)
  · rintro _ ⟨U₁, ⟨hU₁o, h0U₁⟩, rfl⟩ _ ⟨U₂, ⟨hU₂o, h0U₂⟩, rfl⟩
    refine ⟨((↑) : G → H) '' (U₁ ∩ U₂), ⟨U₁ ∩ U₂, ⟨hU₁o.inter hU₂o, h0U₁, h0U₂⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩

/-- Unique extension of an additive group topology `l` on a subgroup `G ≤ H` to an additive group
topology on `H` in which `G` is open (`lattice.tex`, Section 3, proof of Theorem `\label{Th1}`). -/
def extendOpen (l : AddGroupTopologyLattice G) : AddGroupTopologyLattice H :=
  ofPontryaginBasis (extendOpenBasis G l) (isPontryaginBasis_extendOpenBasis G l)

/-- The subgroup `G` is open in `extendOpen G l`. -/
theorem isOpen_extendOpen (l : AddGroupTopologyLattice G) :
    (extendOpen G l).IsOpen (G : Set H) := by
  have heq : (G : Set H) = ((↑) : G → H) '' Set.univ := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩, by rintro ⟨y, -, rfl⟩; exact y.2⟩
  rw [heq]
  exact ofPontryaginBasis_isOpen _ _ ⟨Set.univ, ⟨@isOpen_univ G l.toTopSpace, mem_univ _⟩, rfl⟩

/-- Restricting `extendOpen G l` back to `G` recovers `l`. -/
@[simp, grind =]
theorem restrict_extendOpen (l : AddGroupTopologyLattice G) :
    (extendOpen G l).restrict G = l := by
  refine eq_iff_nhds_zero.mpr (Filter.ext fun S ↦ ?_)
  rw [restrict_nhds, AddSubgroup.coe_zero, extendOpen,
    ((ofPontryaginBasis_hasBasis_nhds_zero _ _).comap ((↑) : G → H)).mem_iff]
  simp only [id_eq]
  let _ : TopologicalSpace G := l.toTopSpace
  rw [nhds_def, mem_nhds_iff]
  refine ⟨fun ⟨_, ⟨U, ⟨hUo, h0U⟩, rfl⟩, hsub⟩ ↦
      ⟨U, by rwa [preimage_image_eq U Subtype.val_injective] at hsub, hUo, h0U⟩,
    fun ⟨U, hUS, hUo, h0U⟩ ↦ ⟨((↑) : G → H) '' U, ⟨U, ⟨hUo, h0U⟩, rfl⟩,
      by rwa [preimage_image_eq U Subtype.val_injective]⟩⟩

/-- Monotonicity of `extendOpen G`. -/
theorem extendOpen_mono : Monotone (extendOpen G) := by
  intro l₁ l₂ hle
  refine le_iff_nhds_zero.mpr (fun S hS ↦ ?_)
  obtain ⟨_, ⟨U, ⟨hUo, h0U⟩, rfl⟩, hsub⟩ :=
    (ofPontryaginBasis_hasBasis_nhds_zero _ _).mem_iff.mp hS
  exact Filter.mem_of_superset ((ofPontryaginBasis_hasBasis_nhds_zero _ _).mem_of_mem
    ⟨U, ⟨le_iff_isOpen.mp hle U hUo, h0U⟩, rfl⟩) hsub

/-- `extendOpen G ⊥ ≤ τ` if and only if `G` is open in `τ`. -/
theorem extendOpen_bot_le_iff (τ : AddGroupTopologyLattice H) :
    extendOpen G ⊥ ≤ τ ↔ τ.IsOpen (G : Set H) := by
  refine ⟨fun hle ↦ le_iff_isOpen.mp hle _ (isOpen_extendOpen G ⊥), fun hG_open ↦ ?_⟩
  refine le_iff_nhds_zero.mpr (fun S hS ↦ ?_)
  obtain ⟨_, ⟨U, ⟨hUo, h0U⟩, rfl⟩, hsub⟩ :=
    (ofPontryaginBasis_hasBasis_nhds_zero _ _).mem_iff.mp hS
  have hU_univ : U = Set.univ := by
    rw [isOpen_def, bot_toTopSpace] at hUo
    exact (@TopologicalSpace.isOpen_top_iff G U).mp hUo |>.resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, h0U⟩)
  subst hU_univ
  have heq : ((↑) : G → H) '' Set.univ = (G : Set H) := by
    ext x
    exact ⟨by rintro ⟨y, -, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
  let _ : TopologicalSpace H := τ.toTopSpace
  exact Filter.mem_of_superset (hG_open.mem_nhds G.zero_mem) (heq ▸ hsub)

/-- If `G` is open in `τ`, then `extendOpen G (τ.restrict G) = τ`. -/
theorem extendOpen_restrict_of_isOpen {τ : AddGroupTopologyLattice H}
    (hG_open : τ.IsOpen (G : Set H)) :
    extendOpen G (τ.restrict G) = τ := by
  refine le_antisymm ?_ ?_
  · refine le_iff_nhds_zero.mpr (fun S hS ↦ ?_)
    obtain ⟨_, ⟨U, ⟨hUo, h0U⟩, rfl⟩, hsub⟩ :=
      (ofPontryaginBasis_hasBasis_nhds_zero _ _).mem_iff.mp hS
    obtain ⟨V, hVo, rfl⟩ := (restrict_isOpen_iff τ G).mp hUo
    have hVG_eq : ((↑) : G → H) '' (((↑) : G → H) ⁻¹' V) = V ∩ (G : Set H) := by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩,
        fun ⟨hxV, hxG⟩ ↦ ⟨⟨x, hxG⟩, hxV, rfl⟩⟩
    let _ : TopologicalSpace H := τ.toTopSpace
    exact Filter.mem_of_superset ((hVo.inter hG_open).mem_nhds ⟨by simpa using h0U, G.zero_mem⟩)
      (hVG_eq ▸ hsub)
  · refine le_iff_nhds_zero.mpr (fun S hS ↦ ?_)
    have hS_res : ((↑) : G → H) ⁻¹' S ∈ (τ.restrict G).nhds 0 := by
      rw [restrict_nhds]
      exact Filter.preimage_mem_comap hS
    let _ : TopologicalSpace G := (τ.restrict G).toTopSpace
    rcases mem_nhds_iff.mp hS_res with ⟨U, hUS, hUo, h0U⟩
    exact Filter.mem_of_superset
      ((ofPontryaginBasis_hasBasis_nhds_zero _ _).mem_of_mem ⟨U, ⟨hUo, h0U⟩, rfl⟩)
      (image_subset_iff.mpr hUS)

/-- Order isomorphism between `AddGroupTopologyLattice G` and the upper interval
`Set.Ici (extendOpen G ⊥)` of topologies on `H` in which `G` is open. -/
def extendOpenOrderIso :
    AddGroupTopologyLattice G ≃o Set.Ici (extendOpen G ⊥) where
  toFun l := ⟨extendOpen G l, extendOpen_mono G bot_le⟩
  invFun τ := τ.1.restrict G
  left_inv l := restrict_extendOpen G l
  right_inv τ :=
    Subtype.ext (extendOpen_restrict_of_isOpen G ((extendOpen_bot_le_iff G τ.1).mp τ.2))
  map_rel_iff' {l₁ l₂} :=
    ⟨fun hle ↦ by
      have hres : (extendOpen G l₁).restrict G ≤ (extendOpen G l₂).restrict G :=
        le_iff_isOpen.mpr fun U ⟨V, hV, hVU⟩ ↦ ⟨V, le_iff_isOpen.mp hle V hV, hVU⟩
      simpa only [restrict_extendOpen] using hres,
    fun hle ↦ extendOpen_mono G hle⟩

/-- `extendOpen G l` is Hausdorff if and only if `l` is Hausdorff. -/
@[simp, grind =]
theorem extendOpen_isHausdorff_iff (l : AddGroupTopologyLattice G) :
    (extendOpen G l).IsHausdorff ↔ l.IsHausdorff := by
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
  · let _ : TopologicalSpace H := (extendOpen G l).toTopSpace
    let _ : TopologicalSpace G := l.toTopSpace
    have _ : T2Space H := hH
    have hind : IsInducing ((↑) : G → H) :=
      ⟨congrArg toTopSpace (restrict_extendOpen G l).symm⟩
    exact (⟨hind, Subtype.val_injective⟩ : IsEmbedding ((↑) : G → H)).t2Space
  · let _ : TopologicalSpace H := (extendOpen G l).toTopSpace
    have _ : IsTopologicalAddGroup H := (extendOpen G l).isTopologicalAddGroup_toTopSpace
    rw [isHausdorff_def, IsTopologicalAddGroup.t2Space_iff_zero_closed, ← isOpen_compl_iff,
      isOpen_iff_mem_nhds]
    intro x hx
    have hx_ne : x ≠ 0 := fun h ↦ hx (Set.mem_singleton_iff.mpr h)
    by_cases hxG : x ∈ G
    · let _ : TopologicalSpace G := l.toTopSpace
      have _ : T2Space G := hH
      let xG : G := ⟨x, hxG⟩
      have hxG_ne : xG ≠ 0 := fun h ↦ hx_ne (congrArg Subtype.val h)
      let U : Set G := ({-xG} : Set G)ᶜ
      have h0U : (0 : G) ∈ U := fun h ↦
        (neg_ne_zero.mpr hxG_ne) (Set.mem_singleton_iff.mp h).symm
      have hU_open : @_root_.IsOpen G l.toTopSpace U := isOpen_compl_singleton
      have h0_nhds : ((↑) : G → H) '' U ∈ @_root_.nhds H (extendOpen G l).toTopSpace 0 :=
        @IsOpen.mem_nhds H (extendOpen G l).toTopSpace _ _
          (ofPontryaginBasis_isOpen (extendOpenBasis G l) (isPontryaginBasis_extendOpenBasis G l)
            ⟨U, ⟨hU_open, h0U⟩, rfl⟩)
          ⟨0, h0U, rfl⟩
      have hx_nhds : (Homeomorph.addLeft x) '' (((↑) : G → H) '' U) ∈ 𝓝 x := by
        simpa using (Homeomorph.addLeft x).isOpenMap.image_mem_nhds h0_nhds
      refine Filter.mem_of_superset hx_nhds ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hx0
      exact hu (Set.mem_singleton_iff.mpr
        (Subtype.ext (eq_neg_of_add_eq_zero_right (Set.mem_singleton_iff.mp hx0))))
    · have h0_nhds : (G : Set H) ∈ 𝓝 (0 : H) := (isOpen_extendOpen G l).mem_nhds G.zero_mem
      have hx_nhds : (Homeomorph.addLeft x) '' (G : Set H) ∈ 𝓝 x := by
        simpa using (Homeomorph.addLeft x).isOpenMap.image_mem_nhds h0_nhds
      refine Filter.mem_of_superset hx_nhds ?_
      rintro _ ⟨g, hg, rfl⟩ hx0
      have hneg_mem : -g ∈ G := G.neg_mem hg
      have hx_eq : x = -g := eq_neg_of_add_eq_zero_left (Set.mem_singleton_iff.mp hx0)
      exact hxG (hx_eq ▸ hneg_mem)

/-- `extendOpen G l` is `k`-maximal if and only if `l` is `k`-maximal. -/
theorem extendOpen_isKMaximal_iff (k : ℕ) (l : AddGroupTopologyLattice G) :
    (extendOpen G l).IsKMaximal k ↔ l.IsKMaximal k := by
  let e := extendOpenOrderIso G
  have hinj : Injective (extendOpen G) := fun a b h ↦ e.injective (Subtype.ext h)
  have htop_eq : extendOpen G ⊤ = ⊤ := congrArg Subtype.val e.map_top
  refine ⟨fun ⟨hH, hlen⟩ ↦ ⟨(extendOpen_isHausdorff_iff G l).mp hH, fun C hC ↦ ?_⟩,
    fun ⟨hH, hlen⟩ ↦ ⟨(extendOpen_isHausdorff_iff G l).mpr hH, fun D hD ↦ ?_⟩⟩
  · have hCe : Order.IsNonRefinableChainBetween (extendOpen G l) ⊤ (extendOpen G '' C) := by
      obtain ⟨hC_chain, hC_sub, hC_max⟩ :=
        (Order.isNonRefinableChainBetween_iff_maximal_Icc hC.le).mp hC
      rw [← htop_eq]
      refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (extendOpen_mono G hC.le)).mpr
        ⟨(extendOpen_mono G).isChain_image hC_chain,
          by rintro _ ⟨x, hx, rfl⟩; exact ⟨extendOpen_mono G (hC_sub hx).1,
            extendOpen_mono G (hC_sub hx).2⟩, fun D hD hDIcc hsub ↦ ?_⟩
      let D' : Set (AddGroupTopologyLattice G) := {l' | extendOpen G l' ∈ D}
      have hD'_eq : D' = C := hC_max D'
        (fun a ha b hb _ ↦ (hD.total ha hb).imp (e.map_rel_iff.mp ·) (e.map_rel_iff.mp ·))
        (fun l' hl' ↦ ⟨e.map_rel_iff.mp (hDIcc hl').1, le_top⟩)
        (fun x hx ↦ hsub ⟨x, hx, rfl⟩)
      ext d
      refine ⟨fun hd ↦ ?_, fun hd ↦ hsub hd⟩
      have hres_eq : extendOpen G (d.restrict G) = d := extendOpen_restrict_of_isOpen G
        ((extendOpen_bot_le_iff G d).mp ((extendOpen_mono G bot_le).trans (hDIcc hd).1))
      have hd_mem : d.restrict G ∈ D' := by change extendOpen G (d.restrict G) ∈ D; rwa [hres_eq]
      rw [hD'_eq] at hd_mem
      exact ⟨d.restrict G, hd_mem, hres_eq⟩
    obtain ⟨hfin, hcard⟩ := hlen (extendOpen G '' C) hCe
    exact ⟨hfin.of_finite_image hinj.injOn, (ncard_image_of_injective C hinj).symm.trans hcard⟩
  · let C : Set (AddGroupTopologyLattice G) := {l' | extendOpen G l' ∈ D}
    have hC_img : extendOpen G '' C = D := by
      ext d
      refine ⟨by rintro ⟨l', hl', rfl⟩; exact hl', fun hd ↦ ?_⟩
      have hres_eq : extendOpen G (d.restrict G) = d := extendOpen_restrict_of_isOpen G
        ((extendOpen_bot_le_iff G d).mp ((extendOpen_mono G bot_le).trans (hD.2.2.1 hd).1))
      refine ⟨d.restrict G, ?_, hres_eq⟩
      change extendOpen G (d.restrict G) ∈ D
      rwa [hres_eq]
    have hC_nr : Order.IsNonRefinableChainBetween l ⊤ C := by
      obtain ⟨hD_chain, hD_sub, hD_max⟩ :=
        (Order.isNonRefinableChainBetween_iff_maximal_Icc hD.le).mp hD
      refine (Order.isNonRefinableChainBetween_iff_maximal_Icc (le_top : l ≤ ⊤)).mpr
        ⟨fun a ha b hb _ ↦ (hD_chain.total ha hb).imp (e.map_rel_iff.mp ·) (e.map_rel_iff.mp ·),
          fun a ha ↦ ⟨e.map_rel_iff.mp (hD_sub ha).1, le_top⟩,
          fun C' hC' hC'Icc hsub ↦ ?_⟩
      have himg_eq : extendOpen G '' C' = D := hD_max (extendOpen G '' C')
        ((extendOpen_mono G).isChain_image hC')
        (by rintro _ ⟨x, hx, rfl⟩; exact ⟨extendOpen_mono G (hC'Icc hx).1,
          htop_eq ▸ extendOpen_mono G (hC'Icc hx).2⟩)
        (by rw [← hC_img]; exact image_mono hsub)
      exact image_injective.mpr hinj (himg_eq.trans hC_img.symm)
    obtain ⟨hfin, hcard⟩ := hlen C hC_nr
    rw [← hC_img]
    exact ⟨hfin.image _, (ncard_image_of_injective C hinj).trans hcard⟩

end ExtendOpen

end AddGroupTopologyLattice

namespace AddGroup

private theorem not_hasPropertyP_two_of_countable (G : Type*) [AddCommGroup G]
    [Infinite G] [Countable G] : ¬ HasPropertyP 2 G := by
  intro hP2
  obtain ⟨_, hQ⟩ := (hasPropertyP_two_iff G).mp hP2
  obtain ⟨τ, hτ1⟩ := AddGroupTopologyLattice.exists_isKMaximal_one_of_infinite G
  exact AddGroupTopologyLattice.not_firstCountableTopology_of_isKMaximal_one hτ1
    (AddGroupTopologyLattice.firstCountableTopology_of_hasPropertyQ_of_countable (hQ τ hτ1))

/-- **Theorem `\label{Th1}` (part 1)**: No infinite abelian group satisfies property $P_2$. -/
theorem not_hasPropertyP_two (H : Type*) [AddCommGroup H] [Infinite H] :
    ¬ HasPropertyP 2 H := by
  intro hP2_H
  let f : ℕ ↪ H := Infinite.natEmbedding H
  let G : AddSubgroup H := AddSubgroup.closure (Set.range f)
  have _ : Infinite G := Set.infinite_coe_iff.mpr
    ((Set.infinite_range_of_injective f.injective).mono AddSubgroup.subset_closure)
  have _ : Countable G := by
    let φ : List (ℕ × ℤ) → G := fun L ↦
      ⟨(L.map fun p ↦ p.2 • f p.1).sum, G.list_sum_mem fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨p, -, rfl⟩
        exact G.zsmul_mem (AddSubgroup.subset_closure ⟨p.1, rfl⟩) p.2⟩
    have hsurj : Function.Surjective φ := fun x ↦ by
      refine AddSubgroup.closure_induction (p := fun y hy ↦ ∃ L : List (ℕ × ℤ), φ L = ⟨y, hy⟩)
        (fun _ ⟨n, hn⟩ ↦ ⟨[(n, 1)], Subtype.ext (by simp [φ, hn])⟩)
        ⟨[], Subtype.ext (by simp [φ])⟩
        (fun a b ha hb ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ↦ ⟨L₁ ++ L₂, Subtype.ext <| by
          have h₁ := congrArg Subtype.val hL₁
          have h₂ := congrArg Subtype.val hL₂
          simp only [φ, List.map_append, List.sum_append] at h₁ h₂ ⊢
          rw [h₁, h₂]⟩)
        (fun a ha ⟨L, hL⟩ ↦ ⟨L.map fun p ↦ (p.1, -p.2), Subtype.ext <| by
          have h₁ : (φ L : H) = a := congrArg Subtype.val hL
          have hneg : ∀ K : List (ℕ × ℤ),
              ((K.map fun p ↦ (p.1, -p.2)).map fun p ↦ p.2 • f p.1).sum =
                -((K.map fun p ↦ p.2 • f p.1).sum) := fun K ↦ by
            induction K with
            | nil => simp
            | cons p K ih =>
              simp only [List.map_cons, List.sum_cons, neg_zsmul, ih]
              abel
          change ((L.map fun p ↦ (p.1, -p.2)).map fun p ↦ p.2 • f p.1).sum = -a
          rw [← h₁]
          exact hneg L⟩) x.2
    exact hsurj.countable
  have hnot_P2_G := not_hasPropertyP_two_of_countable G
  unfold HasPropertyP at hnot_P2_G
  push Not at hnot_P2_G
  obtain ⟨M, hMH, hM_max, hM_inf, hM_no_2⟩ := hnot_P2_G
  have hM_iff := (isMaxChain_hausdorff_iff_isNonRefinableChain hMH).mp hM_max
  have hinj : Injective (AddGroupTopologyLattice.extendOpen G) := fun a b h ↦
    (AddGroupTopologyLattice.extendOpenOrderIso G).injective (Subtype.ext h)
  let N₀ : Set (AddGroupTopologyLattice H) := AddGroupTopologyLattice.extendOpen G '' M
  have hN₀_H : ∀ τ ∈ N₀, τ.IsHausdorff := by
    rintro _ ⟨l, hlM, rfl⟩
    exact (AddGroupTopologyLattice.extendOpen_isHausdorff_iff G l).mpr (hMH l hlM)
  obtain ⟨N_sub, hN_max, hN₀_sub⟩ :=
    (((AddGroupTopologyLattice.extendOpen_mono G).isChain_image hM_iff.1.1).preimage
      _ _ Subtype.val Subtype.val_injective fun _ _ h ↦ h).exists_maxChain
  let N : Set (AddGroupTopologyLattice H) := Subtype.val '' N_sub
  have hNH : ∀ τ ∈ N, τ.IsHausdorff := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hN_max' : IsMaxChain (· ≤ ·)
      (Subtype.val ⁻¹' N : Set {τ : AddGroupTopologyLattice H // τ.IsHausdorff}) := by
    rwa [preimage_image_eq N_sub Subtype.val_injective]
  have hN_iff := (isMaxChain_hausdorff_iff_isNonRefinableChain hNH).mp hN_max'
  have hN₀_N : N₀ ⊆ N := fun τ hτ ↦ ⟨⟨τ, hN₀_H τ hτ⟩, hN₀_sub hτ, rfl⟩
  have hN_inf : N.Infinite := (hM_inf.image hinj.injOn).mono hN₀_N
  obtain ⟨τStar, hτStarN, hτStar2⟩ := hP2_H N hNH hN_max' hN_inf
  let l₁ : AddGroupTopologyLattice G := τStar.restrict G
  have hl₁H : l₁.IsHausdorff := by
    let _ : TopologicalSpace H := τStar.toTopSpace
    let _ : TopologicalSpace G := l₁.toTopSpace
    have _ : T2Space H := hNH τStar hτStarN
    exact (⟨⟨rfl⟩, Subtype.val_injective⟩ : IsEmbedding ((↑) : G → H)).t2Space
  have hres_mono : ∀ {a b : AddGroupTopologyLattice H}, a ≤ b → a.restrict G ≤ b.restrict G :=
    fun hle ↦ AddGroupTopologyLattice.le_iff_isOpen.mpr fun U ⟨V, hV, hVU⟩ ↦
      ⟨V, AddGroupTopologyLattice.le_iff_isOpen.mp hle V hV, hVU⟩
  have hl₁M : l₁ ∈ M := by
    have hins : IsChain (· ≤ ·) (insert l₁ M) := by
      refine hM_iff.1.1.insert fun l hlM _ ↦ ?_
      have hext_N : AddGroupTopologyLattice.extendOpen G l ∈ N := hN₀_N ⟨l, hlM, rfl⟩
      rcases hN_iff.1.1.total hext_N hτStarN with hle | hle
      · exact Or.inr (AddGroupTopologyLattice.restrict_extendOpen G l ▸ hres_mono hle)
      · exact Or.inl (AddGroupTopologyLattice.restrict_extendOpen G l ▸ hres_mono hle)
    by_cases hlow : ∀ l ∈ M, l₁ ≤ l
    · exact hM_iff.2.2 l₁ hl₁H hlow
    · push Not at hlow
      obtain ⟨l₀, hl₀M, hnot_le⟩ := hlow
      have hl₀_le : l₀ ≤ l₁ :=
        (hins.total (mem_insert_of_mem l₁ hl₀M) (mem_insert l₁ M)).resolve_right hnot_le
      exact (Order.isNonRefinableChain_iff_insert.mp hM_iff.1).2 l₁
        ⟨l₀, hl₀M, hl₀_le⟩ ⟨⊤, hM_iff.2.1, le_top⟩ hins
  let M_gt : Set (AddGroupTopologyLattice G) := {l ∈ M | l₁ < l}
  by_cases hM_gt_inf : M_gt.Infinite
  · have hsub_Icc : AddGroupTopologyLattice.extendOpen G '' M_gt ⊆ Set.Icc τStar ⊤ := by
      rintro _ ⟨l, ⟨hlM, hl₁_lt⟩, rfl⟩
      refine ⟨?_, le_top⟩
      have hext_N : AddGroupTopologyLattice.extendOpen G l ∈ N := hN₀_N ⟨l, hlM, rfl⟩
      by_contra hnot_le
      have hle : AddGroupTopologyLattice.extendOpen G l ≤ τStar :=
        (hN_iff.1.1.total hext_N hτStarN).resolve_right hnot_le
      exact hl₁_lt.not_ge (AddGroupTopologyLattice.restrict_extendOpen G l ▸ hres_mono hle)
    have himg_chain : IsChain (· ≤ ·) (AddGroupTopologyLattice.extendOpen G '' M_gt) :=
      (AddGroupTopologyLattice.extendOpen_mono G).isChain_image (hM_iff.1.1.mono fun _ h ↦ h.1)
    obtain ⟨C, hsub_C, hC_nr⟩ :=
      Order.exists_isNonRefinableChainBetween_superset (le_top : τStar ≤ ⊤) himg_chain hsub_Icc
    obtain ⟨hC_fin, _⟩ := hτStar2.2 C hC_nr
    exact (hM_gt_inf.image hinj.injOn) (hC_fin.subset hsub_C)
  · push Not at hM_gt_inf
    have hM_split : M ⊆ {l ∈ M | l ≤ l₁} ∪ M_gt := fun l hlM ↦
      (hM_iff.1.1.total hlM hl₁M).elim (fun hle ↦ Or.inl ⟨hlM, hle⟩) fun hle ↦
        hle.eq_or_lt.elim (fun heq ↦ Or.inl ⟨hlM, heq.ge⟩) fun hlt ↦ Or.inr ⟨hlM, hlt⟩
    have hM_le_inf : {l ∈ M | l ≤ l₁}.Infinite := fun hfin ↦
      hM_inf ((hfin.union hM_gt_inf).subset hM_split)
    obtain ⟨l₀, ⟨hl₀M, hl₀_le⟩, hl₀_ne⟩ := (hM_le_inf.sdiff (finite_singleton l₁)).nonempty
    have hl₀_lt : l₀ < l₁ := lt_of_le_of_ne hl₀_le hl₀_ne
    have hext_N : AddGroupTopologyLattice.extendOpen G l₀ ∈ N := hN₀_N ⟨l₀, hl₀M, rfl⟩
    have hext_le_τStar : AddGroupTopologyLattice.extendOpen G l₀ ≤ τStar := by
      by_contra hnot_le
      have hle : τStar ≤ AddGroupTopologyLattice.extendOpen G l₀ :=
        (hN_iff.1.1.total hτStarN hext_N).resolve_right hnot_le
      exact hl₀_lt.not_ge (AddGroupTopologyLattice.restrict_extendOpen G l₀ ▸ hres_mono hle)
    have hG_open : τStar.IsOpen (G : Set H) :=
      (AddGroupTopologyLattice.extendOpen_bot_le_iff G τStar).mp
        ((AddGroupTopologyLattice.extendOpen_mono G bot_le).trans hext_le_τStar)
    have hτStar_eq : τStar = AddGroupTopologyLattice.extendOpen G l₁ :=
      (AddGroupTopologyLattice.extendOpen_restrict_of_isOpen G hG_open).symm
    exact hM_no_2 l₁ hl₁M ((AddGroupTopologyLattice.extendOpen_isKMaximal_iff G 2 l₁).mp
      (hτStar_eq ▸ hτStar2))

/-- **Theorem `\label{Th1}` (part 2)**: No infinite abelian group satisfies property $P_k$ for any
$k \ge 2$. -/
theorem not_hasPropertyP_of_two_le (G : Type*) [AddCommGroup G] [Infinite G] {k : ℕ}
    (hk : 2 ≤ k) : ¬ HasPropertyP k G := by
  intro hPk
  have hP2 : HasPropertyP 2 G := by
    induction k, hk using Nat.le_induction with
    | base => exact hPk
    | succ m _ ih => exact ih hPk.of_succ
  exact not_hasPropertyP_two G hP2

end AddGroup

namespace Group

/-- Multiplicative counterpart of Theorem `\label{Th1}` (part 1): no infinite commutative group
satisfies property $P_2$. -/
theorem not_hasPropertyP_two (G : Type*) [CommGroup G] [Infinite G] :
    ¬ HasPropertyP 2 G :=
  (hasPropertyP_multiplicative_iff 2 (Additive G)).not.mpr
    (AddGroup.not_hasPropertyP_two (Additive G))

/-- Multiplicative counterpart of Theorem `\label{Th1}` (part 2): no infinite commutative group
satisfies property $P_k$ for any $k \ge 2$. -/
theorem not_hasPropertyP_of_two_le (G : Type*) [CommGroup G] [Infinite G] {k : ℕ}
    (hk : 2 ≤ k) : ¬ HasPropertyP k G :=
  (hasPropertyP_multiplicative_iff k (Additive G)).not.mpr
    (AddGroup.not_hasPropertyP_of_two_le (Additive G) hk)

end Group

/-! ### Remark: Strongly Finite Intersection Property and Pseudo-Intersection Number $\mathfrak{p}$
-/

/-- A family `ℱ` of subsets of `α` has the *strongly finite intersection property* if every finite
subfamily of `ℱ` has infinite intersection (`lattice.tex`, Section 3, line 711). -/
def HasStrongFIP {α : Type*} (ℱ : Set (Set α)) : Prop :=
  ∀ 𝒢 : Finset (Set α), (𝒢 : Set (Set α)) ⊆ ℱ → (⋂ F ∈ 𝒢, F).Infinite

lemma hasStrongFIP_def {α : Type*} (ℱ : Set (Set α)) :
    HasStrongFIP ℱ = (∀ 𝒢 : Finset (Set α), (𝒢 : Set (Set α)) ⊆ ℱ → (⋂ F ∈ 𝒢, F).Infinite) := rfl

@[simp, grind =]
lemma hasStrongFIP_iff {α : Type*} {ℱ : Set (Set α)} :
    HasStrongFIP ℱ ↔ ∀ 𝒢 : Finset (Set α), (𝒢 : Set (Set α)) ⊆ ℱ → (⋂ F ∈ 𝒢, F).Infinite :=
  Iff.rfl

/-- A subset `A` of `α` is a *pseudo-intersection* of a family `ℱ` of subsets of `α` if `A \ F` is
finite for every `F ∈ ℱ` (`lattice.tex`, Section 3, line 712). -/
def IsPseudoIntersection {α : Type*} (A : Set α) (ℱ : Set (Set α)) : Prop :=
  ∀ F ∈ ℱ, (A \ F).Finite

lemma isPseudoIntersection_def {α : Type*} (A : Set α) (ℱ : Set (Set α)) :
    IsPseudoIntersection A ℱ = (∀ F ∈ ℱ, (A \ F).Finite) := rfl

@[simp, grind =]
lemma isPseudoIntersection_iff {α : Type*} {A : Set α} {ℱ : Set (Set α)} :
    IsPseudoIntersection A ℱ ↔ ∀ F ∈ ℱ, (A \ F).Finite := Iff.rfl

/-- The *pseudo-intersection number* $\mathfrak{p}$, defined as the smallest cardinality of a family
of subsets of `ℕ` having the strongly finite intersection property without any infinite
pseudo-intersection (`lattice.tex`, Section 3, line 713). -/
def pseudoIntersectionNumber : Cardinal.{0} :=
  sInf {#ℱ | (ℱ : Set (Set ℕ))
    (_ : HasStrongFIP ℱ ∧ ¬ ∃ A : Set ℕ, A.Infinite ∧ IsPseudoIntersection A ℱ)}

lemma pseudoIntersectionNumber_def :
    pseudoIntersectionNumber =
      sInf {#ℱ | (ℱ : Set (Set ℕ))
        (_ : HasStrongFIP ℱ ∧ ¬ ∃ A : Set ℕ, A.Infinite ∧ IsPseudoIntersection A ℱ)} := rfl

/-- The defining cardinal set for `pseudoIntersectionNumber` is nonempty, witnessed by
`Filter.hyperfilter ℕ`. -/
theorem nonempty_pseudoIntersectionNumber_set :
    {#ℱ | (ℱ : Set (Set ℕ))
      (_ : HasStrongFIP ℱ ∧ ¬ ∃ A : Set ℕ, A.Infinite ∧ IsPseudoIntersection A ℱ)}.Nonempty := by
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let ℱ : Set (Set ℕ) := (U : Filter ℕ).sets
  refine ⟨#ℱ, ℱ, ⟨fun 𝒢 h𝒢 hfin ↦ hfin.notMem_hyperfilter
    ((Filter.biInter_finset_mem 𝒢).mpr fun F hF ↦ h𝒢 hF), fun ⟨A, hAinf, hApi⟩ ↦ ?_⟩, rfl⟩
  let f : ℕ → ℕ := fun n ↦ Nat.nth (· ∈ A) n
  have hf_strict : StrictMono f := Nat.nth_strictMono hAinf
  have hf_mem : ∀ n : ℕ, f n ∈ A := fun n ↦ Nat.nth_mem_of_infinite hAinf n
  let A₁ : Set ℕ := Set.range (fun n : ℕ ↦ f (2 * n))
  have hA₁_inf : A₁.Infinite :=
    Set.infinite_range_of_injective (hf_strict.injective.comp fun a b h ↦ by omega)
  rcases U.mem_or_compl_mem A₁ with hA₁U | hA₁cU
  · have hsub : Set.range (fun n : ℕ ↦ f (2 * n + 1)) ⊆ A \ A₁ := by
      rintro _ ⟨n, rfl⟩
      refine ⟨hf_mem (2 * n + 1), ?_⟩
      rintro ⟨m, hm⟩
      have heq := hf_strict.injective hm
      omega
    exact (Set.infinite_range_of_injective (hf_strict.injective.comp fun a b h ↦ by omega))
      ((hApi A₁ hA₁U).subset hsub)
  · exact hA₁_inf ((hApi A₁ᶜ hA₁cU).subset (by rintro _ ⟨n, rfl⟩; exact ⟨hf_mem (2 * n),
      not_not.mpr ⟨n, rfl⟩⟩))

/-- Upper bound $\mathfrak{p} \le \mathfrak{c}$ (`lattice.tex`, Section 3, line 714). -/
theorem pseudoIntersectionNumber_le_continuum :
    pseudoIntersectionNumber ≤ Cardinal.continuum := by
  obtain ⟨_, ℱ, hℱ, rfl⟩ := nonempty_pseudoIntersectionNumber_set
  have hmem : #ℱ ∈ {#ℱ | (ℱ : Set (Set ℕ))
      (_ : HasStrongFIP ℱ ∧ ¬ ∃ A : Set ℕ, A.Infinite ∧ IsPseudoIntersection A ℱ)} :=
    ⟨ℱ, hℱ, rfl⟩
  refine (csInf_le (OrderBot.bddBelow _) hmem).trans ((mk_set_le ℱ).trans ?_)
  rw [Cardinal.mk_set, Cardinal.mk_denumerable, Cardinal.two_power_aleph0]

namespace AddGroupTopologyLattice

universe u

/-- **Section 3 Remark (lines 716–720)**: For any countably infinite abelian group `G` endowed with
a maximal Hausdorff additive group topology `τ` (`IsKMaximal 1 τ`),
$\mathfrak{p} \le \chi(G, \tau)$. -/
theorem pseudoIntersectionNumber_le_spaceCharacter_of_isKMaximal_one
    {G : Type u} [AddCommGroup G] [Infinite G] [Countable G]
    {τ : AddGroupTopologyLattice G} (hτ : τ.IsKMaximal 1) :
    Cardinal.lift.{u} pseudoIntersectionNumber ≤
      @TopologicalSpace.spaceCharacter G τ.toTopSpace := by
  by_contra! hlt
  obtain ⟨_, hcov⟩ := isKMaximal_one_iff.mp hτ
  let _ : TopologicalSpace G := τ.toTopSpace
  have _ : IsTopologicalAddGroup G := τ.isTopologicalAddGroup_toTopSpace
  obtain ⟨ℬ, hℬ_base_all, hℬ_card⟩ := TopologicalSpace.exists_eq_pointCharacter (0 : G)
  rw [← TopologicalAddGroup.spaceCharacter_eq_pointCharacter_zero] at hℬ_card
  have hnat_eq : #(ULift.{u} ℕ) = #G := by
    rw [Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0, Cardinal.mk_eq_aleph0 G]
  obtain ⟨eU⟩ := Cardinal.eq.mp hnat_eq
  let e : ℕ ≃ G := Equiv.ulift.{u, 0}.symm.trans eU
  let ℱ : Set (Set ℕ) := (fun B : Set G ↦ e ⁻¹' B) '' ℬ
  have hℱ_fip : HasStrongFIP ℱ := by
    intro 𝒢 h𝒢
    have hnhds : (⋂ F ∈ 𝒢, e '' F) ∈ τ.nhds 0 := by
      refine (Filter.biInter_finset_mem 𝒢).mpr fun F hF ↦ ?_
      obtain ⟨B, hBℬ, rfl⟩ := h𝒢 hF
      rw [e.image_preimage]
      exact (hℬ_base_all.1 hBℬ).1.mem_nhds (hℬ_base_all.1 hBℬ).2
    have hinf_G : (⋂ F ∈ 𝒢, e '' F).Infinite := fun hfin ↦
      hcov.ne (eq_top_of_finite_nhds_zero hτ.1 hnhds hfin)
    have himg_eq : e '' (⋂ F ∈ 𝒢, F) = ⋂ F ∈ 𝒢, e '' F := by
      ext y
      simp only [mem_image, mem_iInter]
      exact ⟨fun ⟨x, hx, hxy⟩ F hF ↦ ⟨x, hx F hF, hxy⟩,
        fun hy ↦ ⟨e.symm y, fun F hF ↦ by
          obtain ⟨x, hxF, hxy⟩ := hy F hF
          rwa [← hxy, e.symm_apply_apply], e.apply_symm_apply y⟩⟩
    rw [← himg_eq] at hinf_G
    exact hinf_G.of_image e
  have hℱ_card : Cardinal.lift.{u} #ℱ < Cardinal.lift.{u} pseudoIntersectionNumber := by
    have hℱ_eq : ℱ = Set.range (fun B : ↥ℬ ↦ (e : ℕ → G) ⁻¹' B.1) := by
      ext S
      simp [ℱ]
    have hle : Cardinal.lift.{u} #ℱ ≤ #ℬ := by
      rw [hℱ_eq]
      simpa using Cardinal.mk_range_le_lift (f := fun B : ↥ℬ ↦ (e : ℕ → G) ⁻¹' B.1)
    exact hle.trans_lt (by rwa [hℬ_card])
  have hℱ_card' : #ℱ < pseudoIntersectionNumber := Cardinal.lift_lt.mp hℱ_card
  have hex_pi : ∃ A₀ : Set ℕ, A₀.Infinite ∧ IsPseudoIntersection A₀ ℱ := by
    by_contra hno
    exact hℱ_card'.not_ge (csInf_le (OrderBot.bddBelow _) ⟨ℱ, ⟨hℱ_fip, hno⟩, rfl⟩)
  obtain ⟨A₀, hA₀_inf, hA₀_pi⟩ := hex_pi
  classical
  let x : ℕ → G := fun n ↦ e (Nat.nth (· ∈ A₀) n)
  have hx_inj : Injective x := e.injective.comp (Nat.nth_strictMono hA₀_inf).injective
  let shift : ℕ → ℕ := fun n ↦ if ∃ k : ℕ, x k = 0 ∧ k ≤ n then n + 1 else n
  have hshift_inj : Injective shift := by
    intro a b h
    dsimp only [shift] at h
    split_ifs at h with ha hb hb
    · omega
    · exfalso
      rcases ha with ⟨k, hk0, hka⟩
      exact hb ⟨k, hk0, hka.trans (by omega)⟩
    · exfalso
      rcases hb with ⟨k, hk0, hkb⟩
      exact ha ⟨k, hk0, hkb.trans (by omega)⟩
    · exact h
  let y : ℕ → G := fun n ↦ x (shift n)
  have hy_ne : ∀ n : ℕ, y n ≠ 0 := by
    intro n
    dsimp only [y, shift]
    split_ifs with h0
    · rcases h0 with ⟨k, hk0, hkn⟩
      intro hn
      have hnk : n + 1 = k := hx_inj (hn.trans hk0.symm)
      omega
    · exact fun hn ↦ h0 ⟨n, hn, le_rfl⟩
  have hy_lim : Filter.Tendsto y Filter.atTop (τ.nhds 0) := by
    rw [nhds_def, tendsto_nhds]
    intro U hUo h0U
    obtain ⟨B, hBℬ, hBU⟩ := hℬ_base_all.2 U ⟨hUo, h0U⟩
    have hfin_pre : {n : ℕ | y n ∉ B}.Finite := by
      have hsub : {n : ℕ | y n ∉ B} ⊆
          (fun n ↦ Nat.nth (· ∈ A₀) (shift n)) ⁻¹' (A₀ \ (e ⁻¹' B)) := fun n hn ↦
        ⟨Nat.nth_mem_of_infinite hA₀_inf _, hn⟩
      exact ((hA₀_pi (e ⁻¹' B) ⟨B, hBℬ, rfl⟩).preimage
        ((Nat.nth_strictMono hA₀_inf).injective.comp hshift_inj).injOn).subset hsub
    rw [← Nat.cofinite_eq_atTop]
    exact (Filter.eventually_cofinite.mpr hfin_pre).mono fun _ hnB ↦ hBU hnB
  exact not_tendsto_zero_of_isKMaximal_one hτ hy_ne hy_lim

end AddGroupTopologyLattice

end Papers.arxiv_2310_08269
