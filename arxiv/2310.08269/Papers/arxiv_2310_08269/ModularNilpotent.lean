module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dekui Peng, "The Lattice of Group
   Topologies", arXiv:2310.08269, https://arxiv.org/abs/2310.08269. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2310_08269.Preliminaries

import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.DFinsupp.FiniteInfinite
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Algebra.Group.Subgroup.ModularLaw

/-!
# Countably Infinite Non-Abelian Nilpotent Group with Modular Lattice of Group Topologies

This module formalizes the first part of Section 2 of Dekui Peng, *"On The Lattice of Group
Topologies"* (`arXiv:2310.08269`), resolving Arnautov's Kourovka Notebook Question 14.4(b) in the
affirmative by constructing a countably infinite non-abelian nilpotent group whose lattice of group
topologies $\mathcal{L}_G$ is modular, together with finite and countably infinite torsion
non-nilpotent extensions.

## Main declarations

- `Subgroup.NormalSubgroup`, `Subgroup.NormalSubgroup.instCompleteLattice`,
  `Subgroup.NormalSubgroup.instIsModularLattice`, `Subgroup.NormalSubgroup.isModularLattice_dual`:
  the complete modular lattice of normal subgroups of an arbitrary group $G$, and modularity under
  reverse inclusion `(Subgroup.NormalSubgroup G)ᵒᵈ`.
- `GroupTopologyLattice.oneClosureNormalSubgroup`, `GroupTopologyLattice.ofNormalSubgroup`,
  `Subgroup.mul_coe_eq_self_iff_exists_biUnion_leftCoset`,
  `GroupTopologyLattice.exists_normal_hasBasis_singleton_and_isOpen_iff`,
  `GroupTopologyLattice.finiteNormalSubgroupDualOrderIso`,
  `GroupTopologyLattice.instIsModularLatticeOfFinite`: characterization of group topologies on
  finite groups via normal subgroups, canonical order isomorphism
  `(Subgroup.NormalSubgroup G)ᵒᵈ ≃o GroupTopologyLattice G`, and modularity of $\mathcal{L}_G$ for
  finite groups.
- `Order.isModularLattice_prod`, `OrderIso.isModularLattice`: modularity of Cartesian products and
  order-isomorphic images of modular lattices.
- `Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime`: coprime power membership criterion in groups
  of bounded element-order divisor.
- `GroupTopologyLattice.prod`, `GroupTopologyLattice.prodOrderIsoOfCoprime`,
  `GroupTopologyLattice.isModularLattice_prod_of_coprime`: product group topologies and the order
  isomorphism $\mathcal{L}_H \times \mathcal{L}_F \simeq_o \mathcal{L}_{H \times F}$ when $H$ has
  exponent dividing $m$ coprime to $|F|$.
- `DihedralGroup.isNilpotent_four`, `GroupTopologyLattice.ModularNilpotentWitness`,
  `GroupTopologyLattice.exists_countable_infinite_noncomm_isNilpotent_isModularLattice`: explicit
  witness $(\bigoplus_\omega \mathbb{Z}(3)) \times D_4$ and existence of a countably infinite
  non-abelian nilpotent group with modular $\mathcal{L}_G$.
- `GroupTopologyLattice.not_isNilpotent_perm_fin_three`,
  `GroupTopologyLattice.exists_finite_not_isNilpotent_isModularLattice`,
  `GroupTopologyLattice.ModularTorsionNonNilpotentWitness`,
  `GroupTopologyLattice.exists_countable_infinite_isMulTorsion_not_isNilpotent_isModularLattice`:
  finite ($S_3$) and countably infinite torsion ($(\bigoplus_\omega \mathbb{Z}(5)) \times S_3$)
  non-nilpotent groups with modular $\mathcal{L}_G$.

## Source correspondence

In `lattice.tex` (Section 1, lines 144–146, and Section 2,
lines 270–331):

- Lemma `\label{Le00}` (lines 272–274): `Subgroup.NormalSubgroup`,
  `Subgroup.NormalSubgroup.instCompleteLattice`, `Subgroup.NormalSubgroup.instIsModularLattice`,
  `Subgroup.NormalSubgroup.isModularLattice_dual`.
- Lemma `\label{Le01}` (lines 276–282): `GroupTopologyLattice.oneClosureNormalSubgroup`,
  `GroupTopologyLattice.ofNormalSubgroup`, `Subgroup.mul_coe_eq_self_iff_exists_biUnion_leftCoset`,
  `GroupTopologyLattice.exists_normal_hasBasis_singleton_and_isOpen_iff`,
  `GroupTopologyLattice.finiteNormalSubgroupDualOrderIso`,
  `GroupTopologyLattice.instIsModularLatticeOfFinite`.
- Lemma `\label{Le02}` (lines 284–286): `Order.isModularLattice_prod`.
- Lemma `\label{Le03}` (lines 290–296): `Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime`.
- Theorem `\label{Th0}` and its coprime product proof (lines 144–146, 299–322):
  `GroupTopologyLattice.prod`, `GroupTopologyLattice.prodOrderIsoOfCoprime`,
  `GroupTopologyLattice.isModularLattice_prod_of_coprime`, `DihedralGroup.isNilpotent_four`,
  `GroupTopologyLattice.ModularNilpotentWitness`,
  `GroupTopologyLattice.ModularNilpotentWitness.exists_mul_ne`,
  `GroupTopologyLattice.ModularNilpotentWitness.isNilpotent`,
  `GroupTopologyLattice.ModularNilpotentWitness.isModularLattice`,
  `GroupTopologyLattice.exists_countable_infinite_noncomm_isNilpotent_isModularLattice`.
- Remark `\label{RemModularExtension}` (lines 324–331):
  `GroupTopologyLattice.not_isNilpotent_perm_fin_three`,
  `GroupTopologyLattice.exists_finite_not_isNilpotent_isModularLattice`,
  `GroupTopologyLattice.ModularTorsionNonNilpotentWitness`,
  `GroupTopologyLattice.ModularTorsionNonNilpotentWitness.isMulTorsion`,
  `GroupTopologyLattice.ModularTorsionNonNilpotentWitness.not_isNilpotent`,
  `GroupTopologyLattice.ModularTorsionNonNilpotentWitness.isModularLattice`,
  `GroupTopologyLattice.exists_countable_infinite_isMulTorsion_not_isNilpotent_isModularLattice`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

namespace Papers.arxiv_2310_08269

section ModularLatticeHelpers

/-- Any lattice order-isomorphic to a modular lattice is itself modular. -/
theorem OrderIso.isModularLattice {α β : Type*} [Lattice α] [Lattice β] [IsModularLattice α]
    (e : α ≃o β) : IsModularLattice β where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    rw [← e.symm.le_iff_le] at hxz ⊢
    simpa only [OrderIso.map_inf, OrderIso.map_sup] using sup_inf_le_assoc_of_le (e.symm y) hxz

namespace Order

/-- The Cartesian product `P₁ × P₂` of two modular lattices, ordered componentwise, is a modular
lattice. -/
theorem isModularLattice_prod (P₁ P₂ : Type*) [Lattice P₁] [Lattice P₂] [IsModularLattice P₁]
    [IsModularLattice P₂] : IsModularLattice (P₁ × P₂) where
  sup_inf_le_assoc_of_le {_} y {_} hxz :=
    ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩

attribute [local instance] isModularLattice_prod

end Order

end ModularLatticeHelpers

namespace Subgroup

/-- Bundled normal subgroup of an arbitrary group `G`. Equipped with inclusion order, it forms a
modular complete lattice; its order dual `(Subgroup.NormalSubgroup G)ᵒᵈ` orders normal subgroups by
reverse inclusion. -/
structure NormalSubgroup (G : Type*) [Group G] extends Subgroup G where
  /-- Underlying normality witness in the ambient group `G`. -/
  normal' : toSubgroup.Normal := by infer_instance

namespace NormalSubgroup

section Lattice

variable {G : Type*} [Group G]

/-- The forgetful map `toSubgroup : NormalSubgroup G → Subgroup G` is injective. -/
theorem toSubgroup_injective : Injective (toSubgroup (G := G)) := by
  rintro ⟨N₁, _⟩ ⟨N₂, _⟩ h; cases h; rfl

@[simp, grind =]
lemma toSubgroup_inj {M N : NormalSubgroup G} : M.toSubgroup = N.toSubgroup ↔ M = N :=
  toSubgroup_injective.eq_iff

/-- Membership in `Subgroup.NormalSubgroup G` inherited from the underlying subgroup. -/
instance instSetLike : SetLike (NormalSubgroup G) G where
  coe N := N.toSubgroup
  coe_injective _ _ h := toSubgroup_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `Subgroup.NormalSubgroup G`. -/
instance instPartialOrder : PartialOrder (NormalSubgroup G) :=
  PartialOrder.ofSetLike (NormalSubgroup G)

/-- `Subgroup.NormalSubgroup G` is a `SubgroupClass` of `G`. -/
instance instSubgroupClass : SubgroupClass (NormalSubgroup G) G where
  mul_mem {N} := N.toSubgroup.mul_mem
  one_mem N := N.toSubgroup.one_mem
  inv_mem {N} := N.toSubgroup.inv_mem

/-- Coercion from `Subgroup.NormalSubgroup G` to `Subgroup G`. -/
instance instCoeOutSubgroup : CoeOut (NormalSubgroup G) (Subgroup G) where
  coe := toSubgroup

/-- Every `N : Subgroup.NormalSubgroup G` has normal underlying subgroup `N.toSubgroup`. -/
instance instNormalToSubgroup (N : NormalSubgroup G) : N.toSubgroup.Normal :=
  N.normal'

/-- Two normal subgroups of `G` are equal iff they contain the same elements. -/
@[ext]
theorem ext {M N : NormalSubgroup G} (h : ∀ x : G, x ∈ M ↔ x ∈ N) : M = N :=
  SetLike.ext h

@[simp, grind =]
lemma mem_toSubgroup {N : NormalSubgroup G} {x : G} : x ∈ N.toSubgroup ↔ x ∈ N := Iff.rfl

@[simp, grind =]
lemma coe_toSubgroup (N : NormalSubgroup G) : (N.toSubgroup : Set G) = (N : Set G) := rfl

@[simp, grind =]
lemma toSubgroup_le {M N : NormalSubgroup G} : M.toSubgroup ≤ N.toSubgroup ↔ M ≤ N := Iff.rfl

@[simp, grind =]
lemma toSubgroup_lt {M N : NormalSubgroup G} : M.toSubgroup < N.toSubgroup ↔ M < N := Iff.rfl

/-- Construct an element of `Subgroup.NormalSubgroup G` from `N : Subgroup G` with `[N.Normal]`. -/
def ofSubgroup (N : Subgroup G) [N.Normal] : NormalSubgroup G :=
  ⟨N, inferInstance⟩

lemma ofSubgroup_def (N : Subgroup G) [N.Normal] : ofSubgroup N = ⟨N, inferInstance⟩ := rfl

@[simp, grind =]
lemma toSubgroup_ofSubgroup (N : Subgroup G) [N.Normal] : (ofSubgroup N).toSubgroup = N := rfl

@[simp, grind =]
lemma mem_ofSubgroup (N : Subgroup G) [N.Normal] {x : G} : x ∈ ofSubgroup N ↔ x ∈ N := Iff.rfl

@[simp, grind =]
lemma coe_ofSubgroup (N : Subgroup G) [N.Normal] :
    ((ofSubgroup N : NormalSubgroup G) : Set G) = (N : Set G) := rfl

@[simp, grind =]
lemma ofSubgroup_toSubgroup (N : NormalSubgroup G) : ofSubgroup N.toSubgroup = N := rfl

@[simp, grind =]
lemma ofSubgroup_le_ofSubgroup {M N : Subgroup G} [M.Normal] [N.Normal] :
    ofSubgroup M ≤ ofSubgroup N ↔ M ≤ N := Iff.rfl

@[simp, grind =]
lemma ofSubgroup_inj {M N : Subgroup G} [M.Normal] [N.Normal] :
    ofSubgroup M = ofSubgroup N ↔ M = N :=
  ⟨congrArg toSubgroup, fun h ↦ by subst h; rfl⟩

/-- Top normal subgroup `⊤` (`G` itself). -/
instance instTop : Top (NormalSubgroup G) where
  top := ofSubgroup ⊤

/-- Bottom normal subgroup `⊥` (`{1}`). -/
instance instBot : Bot (NormalSubgroup G) where
  bot := ofSubgroup ⊥

/-- Binary meet `M ⊓ N` of normal subgroups. -/
instance instMin : Min (NormalSubgroup G) where
  min M N := ofSubgroup (M.toSubgroup ⊓ N.toSubgroup)

/-- Binary join `M ⊔ N` of normal subgroups. -/
instance instMax : Max (NormalSubgroup G) where
  max M N := ofSubgroup (M.toSubgroup ⊔ N.toSubgroup)

/-- Infimum of a set of normal subgroups. -/
instance instInfSet : InfSet (NormalSubgroup G) where
  sInf S := ⟨⨅ N ∈ S, N.toSubgroup,
    Subgroup.normal_iInf_normal fun N ↦ Subgroup.normal_iInf_normal fun _ ↦ N.normal'⟩

/-- Supremum of a set of normal subgroups. -/
instance instSupSet : SupSet (NormalSubgroup G) where
  sSup S := ⟨⨆ N ∈ S, N.toSubgroup, Subgroup.biSup_normal S toSubgroup fun N _ ↦ N.normal'⟩

/-- Default inhabitant `⊥` of `Subgroup.NormalSubgroup G`. -/
instance instInhabited : Inhabited (NormalSubgroup G) where
  default := ⊥

@[simp, grind =]
lemma toSubgroup_top : (⊤ : NormalSubgroup G).toSubgroup = ⊤ := rfl

@[simp, grind =]
lemma toSubgroup_bot : (⊥ : NormalSubgroup G).toSubgroup = ⊥ := rfl

@[simp, grind =]
lemma toSubgroup_inf (M N : NormalSubgroup G) :
    (M ⊓ N).toSubgroup = M.toSubgroup ⊓ N.toSubgroup := rfl

@[simp, grind =]
lemma toSubgroup_sup (M N : NormalSubgroup G) :
    (M ⊔ N).toSubgroup = M.toSubgroup ⊔ N.toSubgroup := rfl

@[simp, grind =]
lemma toSubgroup_sInf (S : Set (NormalSubgroup G)) :
    (sInf S).toSubgroup = ⨅ N ∈ S, N.toSubgroup := rfl

@[simp, grind =]
lemma toSubgroup_sSup (S : Set (NormalSubgroup G)) :
    (sSup S).toSubgroup = ⨆ N ∈ S, N.toSubgroup := rfl

/-- Complete lattice structure on `Subgroup.NormalSubgroup G` inherited from `Subgroup G`. -/
instance instCompleteLattice : CompleteLattice (NormalSubgroup G) :=
  toSubgroup_injective.completeLattice toSubgroup .rfl .rfl toSubgroup_sup toSubgroup_inf
    toSubgroup_sSup toSubgroup_sInf toSubgroup_top toSubgroup_bot

@[simp, grind =]
lemma toSubgroup_iInf {ι : Sort*} (f : ι → NormalSubgroup G) :
    (⨅ i, f i).toSubgroup = ⨅ i, (f i).toSubgroup := by
  change (sInf (range f)).toSubgroup = ⨅ i, (f i).toSubgroup
  rw [toSubgroup_sInf, iInf_range]

@[simp, grind =]
lemma toSubgroup_iSup {ι : Sort*} (f : ι → NormalSubgroup G) :
    (⨆ i, f i).toSubgroup = ⨆ i, (f i).toSubgroup := by
  change (sSup (range f)).toSubgroup = ⨆ i, (f i).toSubgroup
  rw [toSubgroup_sSup, iSup_range]

/-- The carrier of the join `M ⊔ N` of two normal subgroups equals their pointwise product
`(M : Set G) * (N : Set G)`. -/
@[simp, grind =]
theorem coe_sup (M N : NormalSubgroup G) :
    ((M ⊔ N : NormalSubgroup G) : Set G) = (M : Set G) * (N : Set G) :=
  Subgroup.mul_normal M.toSubgroup N.toSubgroup

/-- Normal subgroups commute under pointwise set multiplication. -/
theorem coe_mul_comm (M N : NormalSubgroup G) :
    (M : Set G) * (N : Set G) = (N : Set G) * (M : Set G) := by
  rw [← coe_sup, sup_comm, coe_sup]

/-- For any group `G`, `Subgroup.NormalSubgroup G` is a modular lattice via Dedekind's modular law
on normal subgroups. -/
instance instIsModularLattice : IsModularLattice (NormalSubgroup G) where
  sup_inf_le_assoc_of_le {M} K {N} hMN := by
    rw [← toSubgroup_le, toSubgroup_inf, toSubgroup_sup, toSubgroup_sup, toSubgroup_inf]
    have hmul : ((K.toSubgroup ⊔ M.toSubgroup : Subgroup G) : Set G) =
        (K.toSubgroup : Set G) * (M.toSubgroup : Set G) :=
      Subgroup.mul_normal K.toSubgroup M.toSubgroup
    have hded := Subgroup.inf_sup_assoc_of_le (K := N.toSubgroup) hmul hMN
    rw [sup_comm M.toSubgroup K.toSubgroup, inf_comm _ N.toSubgroup, ← hded,
      sup_comm _ M.toSubgroup, inf_comm N.toSubgroup K.toSubgroup]

variable (G) in
/-- For any group `G`, the collection of normal subgroups ordered by reverse inclusion
`(Subgroup.NormalSubgroup G)ᵒᵈ` is a modular lattice. -/
theorem isModularLattice_dual : IsModularLattice (NormalSubgroup G)ᵒᵈ :=
  inferInstance

end Lattice

end NormalSubgroup

section CoprimePowerMembership

/-- If `n` and `m` are coprime natural numbers and every element of `G` has order dividing `n`,
then for any subgroup `H : Subgroup G` and `x : G`, `x ^ m ∈ H` implies `x ∈ H`. -/
theorem mem_of_pow_mem_of_orderOf_dvd_of_coprime {G : Type*} [Group G] {n m : ℕ}
    (hcop : Nat.Coprime n m) (hord : ∀ g : G, orderOf g ∣ n) {H : Subgroup G} {x : G}
    (hxm : x ^ m ∈ H) : x ∈ H := by
  have hxn : x ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (hord x)
  have hbez := Nat.gcd_eq_gcd_ab n m
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hmem : x ^ ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) ∈ H := by
    rw [zpow_add, zpow_mul, zpow_natCast, hxn, one_zpow, one_mul, zpow_mul, zpow_natCast]
    exact H.zpow_mem hxm (Nat.gcdB n m)
  rwa [← hbez, zpow_one] at hmem

/-- For any subgroup `H : Subgroup G`, right-invariance `U * (H : Set G) = U` is equivalent to `U`
being a union of left cosets of `H`. -/
theorem mul_coe_eq_self_iff_exists_biUnion_leftCoset {G : Type*} [Group G] (H : Subgroup G)
    (U : Set G) :
    U * (H : Set G) = U ↔ ∃ S : Set G, U = ⋃ x ∈ S, (fun h ↦ x * h) '' (H : Set G) := by
  refine ⟨fun hmul ↦ ⟨U, Subset.antisymm (fun u hu ↦ mem_biUnion hu ⟨1, H.one_mem, mul_one u⟩) ?_⟩,
    ?_⟩
  · rintro _ hx
    obtain ⟨x, hxU, himg⟩ := mem_iUnion₂.mp hx
    obtain ⟨h, hhH, rfl⟩ := himg
    exact hmul ▸ mul_mem_mul hxU hhH
  · rintro ⟨S, rfl⟩
    refine Subset.antisymm ?_ fun u hu ↦ ⟨u, hu, 1, H.one_mem, mul_one u⟩
    rintro _ ⟨_, hx, k, hkH, rfl⟩
    obtain ⟨x, hxS, himg⟩ := mem_iUnion₂.mp hx
    obtain ⟨h, hhH, rfl⟩ := himg
    exact mem_biUnion hxS ⟨h * k, H.mul_mem hhH hkH, (mul_assoc x h k).symm⟩

end CoprimePowerMembership

end Subgroup

namespace GroupTopologyLattice

section FiniteAndNormalSubgroups

variable {G : Type*} [Group G]

/-- The topological closure of `{1}` (`⊥ : Subgroup G`) in `(G, τ.toTopSpace)`, bundled as a normal
subgroup `Subgroup.NormalSubgroup G`. -/
def oneClosureNormalSubgroup (τ : GroupTopologyLattice G) : Subgroup.NormalSubgroup G :=
  let _ := τ.toTopSpace
  have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  ⟨(⊥ : Subgroup G).topologicalClosure, Subgroup.is_normal_topologicalClosure (⊥ : Subgroup G)⟩

lemma oneClosureNormalSubgroup_def (τ : GroupTopologyLattice G) :
    τ.oneClosureNormalSubgroup =
      let _ := τ.toTopSpace
      have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
      ⟨(⊥ : Subgroup G).topologicalClosure,
        Subgroup.is_normal_topologicalClosure (⊥ : Subgroup G)⟩ := rfl

@[simp, grind =]
lemma coe_oneClosureNormalSubgroup (τ : GroupTopologyLattice G) :
    (τ.oneClosureNormalSubgroup : Set G) = @closure G τ.toTopSpace {(1 : G)} := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  change ((⊥ : Subgroup G).topologicalClosure : Set G) = closure {(1 : G)}
  exact Subgroup.coe_topologicalClosure_bot G

/-- The carrier of `τ.oneClosureNormalSubgroup` is closed in `τ.toTopSpace`. -/
theorem isClosed_oneClosureNormalSubgroup (τ : GroupTopologyLattice G) :
    @IsClosed G τ.toTopSpace (τ.oneClosureNormalSubgroup : Set G) := by
  rw [coe_oneClosureNormalSubgroup]
  exact @isClosed_closure G τ.toTopSpace {(1 : G)}

/-- An element `x : G` belongs to `τ.oneClosureNormalSubgroup` iff `x` belongs to every identity
neighborhood `U ∈ τ.nhds 1`. -/
theorem mem_oneClosureNormalSubgroup_iff_forall_nhds_one (τ : GroupTopologyLattice G) {x : G} :
    x ∈ τ.oneClosureNormalSubgroup ↔ ∀ U ∈ τ.nhds 1, x ∈ U := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [← SetLike.mem_coe, coe_oneClosureNormalSubgroup, R0Space.closure_singleton, ← nhds_def]
  exact Filter.mem_ker

/-- Every `τ`-open subset `U ⊆ G` is right-invariant under multiplication by
`τ.oneClosureNormalSubgroup`: `U * (τ.oneClosureNormalSubgroup : Set G) = U`. -/
theorem IsOpen.mul_oneClosureNormalSubgroup_eq {τ : GroupTopologyLattice G} {U : Set G}
    (hU : τ.IsOpen U) : U * (τ.oneClosureNormalSubgroup : Set G) = U := by
  refine Subset.antisymm ?_ fun u hu ↦ ⟨u, hu, 1, one_mem _, mul_one u⟩
  rintro _ ⟨u, hu, n, hn, rfl⟩
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [isOpen_def] at hU
  have hpre : (fun g ↦ u * g) ⁻¹' U ∈ τ.nhds 1 := by
    rw [nhds_def]
    exact (hU.preimage (continuous_const_mul u)).mem_nhds (by simpa using hu)
  exact (mem_oneClosureNormalSubgroup_iff_forall_nhds_one τ).mp hn _ hpre

/-- Group topology on `G` whose identity neighborhood filter is generated by a single normal
subgroup `N : Subgroup.NormalSubgroup G` (pulled back from the discrete topology on `G ⧸ N`). -/
def ofNormalSubgroup (N : Subgroup.NormalSubgroup G) : GroupTopologyLattice G :=
  comapHom (QuotientGroup.mk' N.toSubgroup) ⊤

lemma ofNormalSubgroup_def (N : Subgroup.NormalSubgroup G) :
    ofNormalSubgroup N = comapHom (QuotientGroup.mk' N.toSubgroup) ⊤ := rfl

private lemma nhds_one_top_eq_pure {H : Type*} [Group H] :
    (⊤ : GroupTopologyLattice H).nhds 1 = pure 1 := by
  rw [nhds_def, top_toTopSpace]
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  exact nhds_discrete H ▸ rfl

/-- The identity neighborhood filter of `ofNormalSubgroup N` has singleton basis `{(N : Set G)}`. -/
theorem hasBasis_nhds_one_ofNormalSubgroup (N : Subgroup.NormalSubgroup G) :
    ((ofNormalSubgroup N).nhds 1).HasBasis (· = (N : Set G)) id := by
  rw [ofNormalSubgroup_def, comapHom_nhds, map_one, nhds_one_top_eq_pure, Filter.comap_pure]
  have hpre : (QuotientGroup.mk' N.toSubgroup) ⁻¹' {(1 : G ⧸ N.toSubgroup)} = (N : Set G) := by
    ext x
    simp [QuotientGroup.eq_one_iff]
  rw [hpre]
  exact ⟨fun S ↦ ⟨fun hS ↦ ⟨(N : Set G), rfl, hS⟩, by rintro ⟨_, rfl, hS⟩; exact hS⟩⟩

/-- A set `U ⊆ G` is open in `ofNormalSubgroup N` iff `U * (N : Set G) = U`. -/
@[simp, grind =]
theorem ofNormalSubgroup_isOpen_iff (N : Subgroup.NormalSubgroup G) {U : Set G} :
    (ofNormalSubgroup N).IsOpen U ↔ U * (N : Set G) = U := by
  rw [ofNormalSubgroup_def, comapHom_isOpen_iff]
  refine ⟨?_, fun hmul ↦ ⟨((↑) : G → G ⧸ N.toSubgroup) '' U, ?_, ?_⟩⟩
  · rintro ⟨V, -, rfl⟩
    refine Subset.antisymm ?_ fun u hu ↦ ⟨u, hu, 1, N.one_mem, mul_one u⟩
    rintro _ ⟨u, hu, n, hn, rfl⟩
    change QuotientGroup.mk' N.toSubgroup (u * n) ∈ V
    have hmk : QuotientGroup.mk' N.toSubgroup (u * n) = QuotientGroup.mk' N.toSubgroup u := by
      rw [map_mul, QuotientGroup.mk'_apply N.toSubgroup n, (QuotientGroup.eq_one_iff n).mpr hn,
        mul_one]
    rwa [hmk]
  · rw [isOpen_def, top_toTopSpace]
    let _ : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
    have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
    exact isOpen_discrete _
  · ext x
    simp only [mem_preimage, QuotientGroup.mk'_apply, mem_image]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmem : u⁻¹ * x ∈ N.toSubgroup := QuotientGroup.eq.mp hux
    have hprod : u * (u⁻¹ * x) ∈ U * (N : Set G) := mul_mem_mul hu hmem
    rwa [mul_inv_cancel_left, hmul] at hprod

/-- `(N : Set G)` is open in `ofNormalSubgroup N`. -/
theorem ofNormalSubgroup_isOpen_self (N : Subgroup.NormalSubgroup G) :
    (ofNormalSubgroup N).IsOpen (N : Set G) := by
  rw [ofNormalSubgroup_isOpen_iff]
  exact Subset.antisymm (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact N.mul_mem ha hb)
    (fun a ha ↦ ⟨a, ha, 1, N.one_mem, mul_one a⟩)

/-- The closure of `{1}` in `ofNormalSubgroup N` recovers `N`. -/
@[simp, grind =]
theorem oneClosureNormalSubgroup_ofNormalSubgroup (N : Subgroup.NormalSubgroup G) :
    (ofNormalSubgroup N).oneClosureNormalSubgroup = N := by
  ext x
  rw [mem_oneClosureNormalSubgroup_iff_forall_nhds_one]
  have hbas := hasBasis_nhds_one_ofNormalSubgroup N
  refine ⟨fun hx ↦ hx (N : Set G) (hbas.mem_of_mem rfl), fun hx U hU ↦ ?_⟩
  obtain ⟨_, rfl, hNU⟩ := hbas.mem_iff.mp hU
  exact hNU hx

/-- `ofNormalSubgroup` reverses inclusion: `ofNormalSubgroup M ≤ ofNormalSubgroup N ↔ N ≤ M`. -/
@[simp, grind =]
theorem ofNormalSubgroup_le_iff {M N : Subgroup.NormalSubgroup G} :
    ofNormalSubgroup M ≤ ofNormalSubgroup N ↔ N ≤ M := by
  rw [le_iff_nhds_one]
  have hM := hasBasis_nhds_one_ofNormalSubgroup M
  have hN := hasBasis_nhds_one_ofNormalSubgroup N
  refine ⟨fun hle x hxN ↦ ?_, fun hNM S hS ↦ ?_⟩
  · have hmem : (M : Set G) ∈ (ofNormalSubgroup N).nhds 1 := hle (hM.mem_of_mem rfl)
    obtain ⟨_, rfl, hsub⟩ := hN.mem_iff.mp hmem
    exact hsub hxN
  · obtain ⟨_, rfl, hMS⟩ := hM.mem_iff.mp hS
    exact hN.mem_iff.mpr ⟨(N : Set G), rfl, Set.Subset.trans hNM hMS⟩

/-- On a finite group `G`, `τ.oneClosureNormalSubgroup` is open in `τ`. -/
theorem oneClosureNormalSubgroup_isOpen [Finite G] (τ : GroupTopologyLattice G) :
    τ.IsOpen (τ.oneClosureNormalSubgroup : Set G) := by
  let _ := τ.toTopSpace; have : IsTopologicalGroup G := τ.isTopologicalGroup_toTopSpace
  rw [isOpen_def, ← Subgroup.NormalSubgroup.coe_toSubgroup]
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex τ.oneClosureNormalSubgroup.toSubgroup
    (isClosed_oneClosureNormalSubgroup τ)

/-- On a finite group `G`, every group topology `τ` equals `ofNormalSubgroup` of the closure of
`{1}` in `τ`. -/
@[simp, grind =]
theorem ofNormalSubgroup_oneClosureNormalSubgroup [Finite G] (τ : GroupTopologyLattice G) :
    ofNormalSubgroup τ.oneClosureNormalSubgroup = τ := by
  apply eq_of_hasBasis_nhds_one (ℬ := {(τ.oneClosureNormalSubgroup : Set G)})
  · refine ⟨fun S ↦ ?_⟩
    rw [(hasBasis_nhds_one_ofNormalSubgroup τ.oneClosureNormalSubgroup).mem_iff]
    simp
  · refine ⟨fun S ↦ ⟨fun hS ↦ ⟨(τ.oneClosureNormalSubgroup : Set G), rfl, fun x hx ↦
        (mem_oneClosureNormalSubgroup_iff_forall_nhds_one τ).mp hx S hS⟩, ?_⟩⟩
    rintro ⟨_, rfl, hsub⟩
    let _ := τ.toTopSpace
    have hopen : @_root_.IsOpen G τ.toTopSpace (τ.oneClosureNormalSubgroup : Set G) := by
      rw [← isOpen_def]; exact oneClosureNormalSubgroup_isOpen τ
    rw [nhds_def]
    exact Filter.mem_of_superset (hopen.mem_nhds (one_mem _)) hsub

/-- On a finite group `G`, `{(τ.oneClosureNormalSubgroup : Set G)}` forms a neighborhood basis at
`1` for `τ`. -/
theorem hasBasis_nhds_one_oneClosureNormalSubgroup [Finite G] (τ : GroupTopologyLattice G) :
    (τ.nhds 1).HasBasis (· = (τ.oneClosureNormalSubgroup : Set G)) id := by
  have h := hasBasis_nhds_one_ofNormalSubgroup τ.oneClosureNormalSubgroup
  rwa [ofNormalSubgroup_oneClosureNormalSubgroup τ] at h

/-- On a finite group `G` equipped with a group topology `τ`, there exists a normal subgroup `H`
(explicitly the closure of `{1}` in `τ`) such that `{H}` is an open neighborhood basis at `1` and a
subset `U ⊆ G` is `τ`-open iff `U` is a union of left cosets of `H` (equivalently `U * H = U`). -/
theorem exists_normal_hasBasis_singleton_and_isOpen_iff [Finite G] (τ : GroupTopologyLattice G) :
    ∃ (H : Subgroup G) (_ : H.Normal),
      (H : Set G) = @closure G τ.toTopSpace {(1 : G)} ∧
      (τ.IsOpen (H : Set G) ∧ (τ.nhds 1).HasBasis (· = (H : Set G)) id) ∧
      (∀ U : Set G, τ.IsOpen U ↔ ∃ S : Set G, U = ⋃ x ∈ S, (fun h ↦ x * h) '' (H : Set G)) ∧
      (∀ U : Set G, τ.IsOpen U ↔ U * (H : Set G) = U) := by
  refine ⟨τ.oneClosureNormalSubgroup.toSubgroup, inferInstance, coe_oneClosureNormalSubgroup τ,
    ⟨oneClosureNormalSubgroup_isOpen τ, hasBasis_nhds_one_oneClosureNormalSubgroup τ⟩,
    fun U ↦ ?_, fun U ↦ ?_⟩
  · conv_lhs => rw [← ofNormalSubgroup_oneClosureNormalSubgroup τ]
    rw [ofNormalSubgroup_isOpen_iff, ← Subgroup.NormalSubgroup.coe_toSubgroup,
      Subgroup.mul_coe_eq_self_iff_exists_biUnion_leftCoset]
  · conv_lhs => rw [← ofNormalSubgroup_oneClosureNormalSubgroup τ]
    rw [ofNormalSubgroup_isOpen_iff, ← Subgroup.NormalSubgroup.coe_toSubgroup]

variable (G) in
/-- Canonical order isomorphism between normal subgroups of a finite group `G` ordered by reverse
inclusion and the lattice of group topologies `GroupTopologyLattice G`. -/
def finiteNormalSubgroupDualOrderIso [Finite G] :
    (Subgroup.NormalSubgroup G)ᵒᵈ ≃o GroupTopologyLattice G where
  toFun d := ofNormalSubgroup (OrderDual.ofDual d)
  invFun τ := OrderDual.toDual τ.oneClosureNormalSubgroup
  left_inv d := by simp
  right_inv τ := ofNormalSubgroup_oneClosureNormalSubgroup τ
  map_rel_iff' := ofNormalSubgroup_le_iff

variable (G) in
lemma finiteNormalSubgroupDualOrderIso_def [Finite G] :
    finiteNormalSubgroupDualOrderIso G =
      { toFun := fun d ↦ ofNormalSubgroup (OrderDual.ofDual d)
        invFun := fun τ ↦ OrderDual.toDual τ.oneClosureNormalSubgroup
        left_inv := fun d ↦ by simp
        right_inv := ofNormalSubgroup_oneClosureNormalSubgroup
        map_rel_iff' := ofNormalSubgroup_le_iff } := rfl

@[simp, grind =]
lemma finiteNormalSubgroupDualOrderIso_apply [Finite G] (d : (Subgroup.NormalSubgroup G)ᵒᵈ) :
    finiteNormalSubgroupDualOrderIso G d = ofNormalSubgroup (OrderDual.ofDual d) := rfl

@[simp, grind =]
lemma finiteNormalSubgroupDualOrderIso_symm_apply [Finite G] (τ : GroupTopologyLattice G) :
    (finiteNormalSubgroupDualOrderIso G).symm τ = OrderDual.toDual τ.oneClosureNormalSubgroup := rfl

/-- For every finite group `G`, the lattice of group topologies `GroupTopologyLattice G` is
modular. -/
instance instIsModularLatticeOfFinite [Finite G] : IsModularLattice (GroupTopologyLattice G) :=
  OrderIso.isModularLattice (finiteNormalSubgroupDualOrderIso G)

end FiniteAndNormalSubgroups

section CoprimeProductDecomposition

variable {H F : Type*} [Group H] [Group F]

/-- Product group topology `τ_H × τ_F` on `H × F` constructed from `τ_H : GroupTopologyLattice H`
and `τ_F : GroupTopologyLattice F`. -/
def prod (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) :
    GroupTopologyLattice (H × F) :=
  mk' (@instTopologicalSpaceProd H F τ_H.toTopSpace τ_F.toTopSpace)
    (let _ := τ_H.toTopSpace; let _ := τ_F.toTopSpace
     have : IsTopologicalGroup H := τ_H.isTopologicalGroup_toTopSpace
     have : IsTopologicalGroup F := τ_F.isTopologicalGroup_toTopSpace
     Prod.instIsTopologicalGroup)

lemma prod_def (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) :
    prod τ_H τ_F =
      mk' (@instTopologicalSpaceProd H F τ_H.toTopSpace τ_F.toTopSpace)
        (let _ := τ_H.toTopSpace; let _ := τ_F.toTopSpace
         have : IsTopologicalGroup H := τ_H.isTopologicalGroup_toTopSpace
         have : IsTopologicalGroup F := τ_F.isTopologicalGroup_toTopSpace
         Prod.instIsTopologicalGroup) := rfl

@[simp, grind =]
lemma prod_toTopSpace (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) :
    (prod τ_H τ_F).toTopSpace = @instTopologicalSpaceProd H F τ_H.toTopSpace τ_F.toTopSpace := rfl

@[simp, grind =]
lemma prod_nhds (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) (p : H × F) :
    (prod τ_H τ_F).nhds p = τ_H.nhds p.1 ×ˢ τ_F.nhds p.2 := by
  rw [nhds_def, prod_toTopSpace, @nhds_prod_eq H F τ_H.toTopSpace τ_F.toTopSpace p.1 p.2,
    ← nhds_def, ← nhds_def]

/-- If `U` is `τ_H`-open and `V` is `τ_F`-open, then `U ×ˢ V` is `(prod τ_H τ_F)`-open. -/
theorem prod_isOpen_prod {τ_H : GroupTopologyLattice H} {τ_F : GroupTopologyLattice F}
    {U : Set H} {V : Set F} (hU : τ_H.IsOpen U) (hV : τ_F.IsOpen V) :
    (prod τ_H τ_F).IsOpen (U ×ˢ V) := by
  rw [isOpen_def, prod_toTopSpace]
  rw [isOpen_def] at hU hV
  exact @IsOpen.prod H F τ_H.toTopSpace τ_F.toTopSpace U V hU hV

/-- Pulling back `prod τ_H τ_F` along `MonoidHom.inl H F` recovers `τ_H`. -/
@[simp, grind =]
theorem comapHom_inl_prod (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) :
    comapHom (MonoidHom.inl H F) (prod τ_H τ_F) = τ_H := by
  rw [eq_iff_nhds_one, comapHom_nhds, MonoidHom.inl_apply, prod_nhds]
  ext S
  rw [Filter.mem_comap]
  refine ⟨fun ⟨W, hW, hWS⟩ ↦ ?_, fun hS ↦ ⟨S ×ˢ univ, Filter.prod_mem_prod hS univ_mem, ?_⟩⟩
  · obtain ⟨A, hA, B, hB, hABW⟩ := Filter.mem_prod_iff.mp hW
    have h1B : (1 : F) ∈ B := @mem_of_mem_nhds F τ_F.toTopSpace 1 B hB
    exact Filter.mem_of_superset hA fun x hx ↦ hWS (hABW ⟨hx, h1B⟩)
  · rintro x ⟨hx, -⟩; exact hx

/-- Pulling back `prod τ_H τ_F` along `MonoidHom.inr H F` recovers `τ_F`. -/
@[simp, grind =]
theorem comapHom_inr_prod (τ_H : GroupTopologyLattice H) (τ_F : GroupTopologyLattice F) :
    comapHom (MonoidHom.inr H F) (prod τ_H τ_F) = τ_F := by
  rw [eq_iff_nhds_one, comapHom_nhds, MonoidHom.inr_apply, prod_nhds]
  ext S
  rw [Filter.mem_comap]
  refine ⟨fun ⟨W, hW, hWS⟩ ↦ ?_, fun hS ↦ ⟨univ ×ˢ S, Filter.prod_mem_prod univ_mem hS, ?_⟩⟩
  · obtain ⟨A, hA, B, hB, hABW⟩ := Filter.mem_prod_iff.mp hW
    have h1A : (1 : H) ∈ A := @mem_of_mem_nhds H τ_H.toTopSpace 1 A hA
    exact Filter.mem_of_superset hB fun y hy ↦ hWS (hABW ⟨h1A, hy⟩)
  · rintro y ⟨-, hy⟩; exact hy

private lemma comapHom_mono {G₁ G₂ : Type*} [Group G₁] [Group G₂] (f : G₁ →* G₂)
    {α β : GroupTopologyLattice G₂} (hab : α ≤ β) : comapHom f α ≤ comapHom f β := by
  rw [le_iff_nhds_one, comapHom_nhds, comapHom_nhds]
  exact Filter.comap_mono (by simpa [map_one] using le_iff_nhds_one.mp hab)

/-- Product of group topologies is componentwise order-reflecting and monotone. -/
@[simp, grind =]
theorem prod_le_prod_iff {σ_H τ_H : GroupTopologyLattice H} {σ_F τ_F : GroupTopologyLattice F} :
    prod σ_H σ_F ≤ prod τ_H τ_F ↔ σ_H ≤ τ_H ∧ σ_F ≤ τ_F := by
  refine ⟨fun h ↦ ⟨by simpa using comapHom_mono (MonoidHom.inl H F) h,
    by simpa using comapHom_mono (MonoidHom.inr H F) h⟩, fun ⟨hH, hF⟩ ↦ ?_⟩
  rw [le_iff_nhds_one] at hH hF ⊢
  change (prod τ_H τ_F).nhds (1, 1) ≤ (prod σ_H σ_F).nhds (1, 1)
  rw [prod_nhds, prod_nhds]
  exact Filter.prod_mono hH hF

/-- When `F` is finite, every element of `H` satisfies `x ^ m = 1`, and `m` is coprime to
`Nat.card F`, every group topology `τ` on `H × F` decomposes as the product of its coordinate
pullback topologies along `MonoidHom.inl H F` and `MonoidHom.inr H F`. -/
theorem prod_comapHom_inl_inr_eq_of_coprime [Finite F] {m : ℕ} (hexp : ∀ x : H, x ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card F)) (τ : GroupTopologyLattice (H × F)) :
    prod (comapHom (MonoidHom.inl H F) τ) (comapHom (MonoidHom.inr H F) τ) = τ := by
  let τ_H := comapHom (MonoidHom.inl H F) τ
  let τ_F := comapHom (MonoidHom.inr H F) τ
  let N : Subgroup (H × F) := τ.oneClosureNormalSubgroup.toSubgroup
  let N₁ : Subgroup H := N.comap (MonoidHom.inl H F)
  let N₂ : Subgroup F := N.comap (MonoidHom.inr H F)
  have hordH : ∀ x : H, orderOf x ∣ m := fun x ↦ orderOf_dvd_of_pow_eq_one (hexp x)
  have hordF : ∀ y : F, orderOf y ∣ Nat.card F := orderOf_dvd_natCard
  have hN_iff : ∀ p : H × F, p ∈ N ↔ p.1 ∈ N₁ ∧ p.2 ∈ N₂ := by
    rintro ⟨x, y⟩
    refine ⟨fun hxy ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
    · have hpow : (x, y) ^ Nat.card F ∈ N := N.pow_mem hxy (Nat.card F)
      rw [Prod.pow_def, orderOf_dvd_iff_pow_eq_one.mp (hordF y)] at hpow
      exact Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime hcop hordH (H := N₁) hpow
    · have hpow : (x, y) ^ m ∈ N := N.pow_mem hxy m
      rw [Prod.pow_def, hexp x] at hpow
      exact Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime hcop.symm hordF (H := N₂) hpow
    · simpa using N.mul_mem hx hy
  have hN₂_eq : τ_F.oneClosureNormalSubgroup.toSubgroup = N₂ := by
    ext y
    rw [Subgroup.NormalSubgroup.mem_toSubgroup, mem_oneClosureNormalSubgroup_iff_forall_nhds_one]
    change (∀ V ∈ τ_F.nhds 1, y ∈ V) ↔ (1, y) ∈ τ.oneClosureNormalSubgroup
    rw [mem_oneClosureNormalSubgroup_iff_forall_nhds_one]
    change (∀ V ∈ (comapHom (MonoidHom.inr H F) τ).nhds 1, y ∈ V) ↔ ∀ U ∈ τ.nhds (1, 1), (1, y) ∈ U
    rw [comapHom_nhds, MonoidHom.inr_apply]
    refine ⟨fun h U hU ↦ h _ (Filter.preimage_mem_comap hU), fun h V hV ↦ ?_⟩
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp hV
    exact hUV (h U hU)
  let K : Subgroup (H × F) := N₂.comap (MonoidHom.snd H F)
  have hK_pre : (K : Set (H × F)) = (fun g : H × F ↦ g ^ m) ⁻¹' (N : Set (H × F)) := by
    ext ⟨x, y⟩
    change y ∈ N₂ ↔ (x, y) ^ m ∈ N
    rw [Prod.pow_def, hN_iff, hexp x]
    exact ⟨fun hy ↦ ⟨N₁.one_mem, N₂.pow_mem hy m⟩, fun ⟨_, hym⟩ ↦
      Subgroup.mem_of_pow_mem_of_orderOf_dvd_of_coprime hcop.symm hordF (H := N₂) hym⟩
  have hK_open : τ.IsOpen (K : Set (H × F)) := by
    let _ := τ.toTopSpace
    have : IsTopologicalGroup (H × F) := τ.isTopologicalGroup_toTopSpace
    have hK_closed : IsClosed (K : Set (H × F)) := by
      rw [hK_pre]
      exact (isClosed_oneClosureNormalSubgroup τ).preimage (continuous_pow m)
    rw [isOpen_def]
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex K hK_closed
  have hK_nhds : (K : Set (H × F)) ∈ τ.nhds (1, 1) := by
    let _ := τ.toTopSpace
    rw [isOpen_def] at hK_open
    rw [nhds_def]
    exact hK_open.mem_nhds K.one_mem
  have hN₂_coe : (τ_F.oneClosureNormalSubgroup : Set F) = (N₂ : Set F) := by
    rw [← Subgroup.NormalSubgroup.coe_toSubgroup, hN₂_eq]
  have hbas_F : (τ_F.nhds 1).HasBasis (· = (N₂ : Set F)) id :=
    hN₂_coe ▸ hasBasis_nhds_one_oneClosureNormalSubgroup τ_F
  rw [eq_iff_nhds_one]
  change (prod τ_H τ_F).nhds (1, 1) = τ.nhds (1, 1)
  rw [prod_nhds]
  refine le_antisymm ?_ ?_
  · intro W hW
    let _ := τ.toTopSpace
    rw [nhds_def, mem_nhds_iff] at hW
    obtain ⟨U₀, hU₀W, hU₀_open, h1U₀⟩ := hW
    rw [isOpen_def] at hK_open
    let U : Set (H × F) := U₀ ∩ (K : Set (H × F))
    have hU_open : τ.IsOpen U := by
      rw [isOpen_def]; exact hU₀_open.inter hK_open
    have h1U : ((1 : H), (1 : F)) ∈ U := ⟨h1U₀, K.one_mem⟩
    let U₁ : Set H := (MonoidHom.inl H F) ⁻¹' U
    have hU₁_nhds : U₁ ∈ τ_H.nhds 1 := by
      change U₁ ∈ (comapHom (MonoidHom.inl H F) τ).nhds 1
      rw [comapHom_nhds, MonoidHom.inl_apply]
      refine Filter.preimage_mem_comap ?_
      rw [nhds_def]; exact (isOpen_def τ U ▸ hU_open).mem_nhds h1U
    have hN₂_nhds : (N₂ : Set F) ∈ τ_F.nhds 1 := hbas_F.mem_of_mem rfl
    refine Filter.mem_of_superset (Filter.prod_mem_prod hU₁_nhds hN₂_nhds) ?_
    rintro ⟨x, y⟩ ⟨hxU₁, hyN₂⟩
    have h1yN : ((1 : H), y) ∈ (τ.oneClosureNormalSubgroup : Set (H × F)) :=
      (hN_iff (1, y)).mpr ⟨N₁.one_mem, hyN₂⟩
    have hprod : (x, 1) * (1, y) ∈ U * (τ.oneClosureNormalSubgroup : Set (H × F)) :=
      mul_mem_mul hxU₁ h1yN
    rw [hU_open.mul_oneClosureNormalSubgroup_eq, Prod.mk_mul_mk, mul_one, one_mul] at hprod
    exact hU₀W hprod.1
  · intro S hS
    obtain ⟨V, hV, B, hB, hVBS⟩ := Filter.mem_prod_iff.mp hS
    obtain ⟨_, rfl, hN₂B⟩ := hbas_F.mem_iff.mp hB
    change V ∈ (comapHom (MonoidHom.inl H F) τ).nhds 1 at hV
    rw [comapHom_nhds, MonoidHom.inl_apply, Filter.mem_comap] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    let _ := τ.toTopSpace
    have hWK : W ∩ (K : Set (H × F)) ∈ @_root_.nhds (H × F) τ.toTopSpace (1, 1) := by
      rw [← nhds_def]; exact Filter.inter_mem hW hK_nhds
    obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hWK
    have hU_τ : τ.IsOpen U := hU_open
    rw [nhds_def]
    refine Filter.mem_of_superset (hU_open.mem_nhds h1U) ?_
    rintro ⟨x, y⟩ hxyU
    have hyN₂ : y ∈ N₂ := (hU_sub hxyU).2
    have h1yinvN : ((1 : H), y⁻¹) ∈ (τ.oneClosureNormalSubgroup : Set (H × F)) :=
      (hN_iff (1, y⁻¹)).mpr ⟨N₁.one_mem, N₂.inv_mem hyN₂⟩
    have hx1U : (x, (1 : F)) ∈ U := by
      have hprod : (x, y) * (1, y⁻¹) ∈ U * (τ.oneClosureNormalSubgroup : Set (H × F)) :=
        mul_mem_mul hxyU h1yinvN
      rwa [hU_τ.mul_oneClosureNormalSubgroup_eq, Prod.mk_mul_mk, mul_one, mul_inv_cancel] at hprod
    exact hVBS ⟨hWV (hU_sub hx1U).1, hN₂B hyN₂⟩

/-- Order isomorphism `GroupTopologyLattice H × GroupTopologyLattice F ≃o
GroupTopologyLattice (H × F)` when `F` is finite and `H` has exponent dividing `m` coprime to
`Nat.card F`. -/
def prodOrderIsoOfCoprime [Finite F] {m : ℕ} (hexp : ∀ x : H, x ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card F)) :
    GroupTopologyLattice H × GroupTopologyLattice F ≃o GroupTopologyLattice (H × F) where
  toFun p := prod p.1 p.2
  invFun τ := (comapHom (MonoidHom.inl H F) τ, comapHom (MonoidHom.inr H F) τ)
  left_inv p := Prod.ext (comapHom_inl_prod p.1 p.2) (comapHom_inr_prod p.1 p.2)
  right_inv τ := prod_comapHom_inl_inr_eq_of_coprime hexp hcop τ
  map_rel_iff' := prod_le_prod_iff

lemma prodOrderIsoOfCoprime_def [Finite F] {m : ℕ} (hexp : ∀ x : H, x ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card F)) :
    prodOrderIsoOfCoprime hexp hcop =
      { toFun := fun p ↦ prod p.1 p.2
        invFun := fun τ ↦ (comapHom (MonoidHom.inl H F) τ, comapHom (MonoidHom.inr H F) τ)
        left_inv := fun p ↦ Prod.ext (comapHom_inl_prod p.1 p.2) (comapHom_inr_prod p.1 p.2)
        right_inv := prod_comapHom_inl_inr_eq_of_coprime hexp hcop
        map_rel_iff' := prod_le_prod_iff } := rfl

@[simp, grind =]
lemma prodOrderIsoOfCoprime_apply [Finite F] {m : ℕ} (hexp : ∀ x : H, x ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card F)) (p : GroupTopologyLattice H × GroupTopologyLattice F) :
    prodOrderIsoOfCoprime hexp hcop p = prod p.1 p.2 := rfl

@[simp, grind =]
lemma prodOrderIsoOfCoprime_symm_apply [Finite F] {m : ℕ} (hexp : ∀ x : H, x ^ m = 1)
    (hcop : Nat.Coprime m (Nat.card F)) (τ : GroupTopologyLattice (H × F)) :
    (prodOrderIsoOfCoprime hexp hcop).symm τ =
      (comapHom (MonoidHom.inl H F) τ, comapHom (MonoidHom.inr H F) τ) := rfl

/-- If `GroupTopologyLattice H` is modular, `F` is finite, every element of `H` satisfies
`x ^ m = 1`, and `Nat.Coprime m (Nat.card F)`, then `GroupTopologyLattice (H × F)` is modular. -/
theorem isModularLattice_prod_of_coprime [IsModularLattice (GroupTopologyLattice H)] [Finite F]
    {m : ℕ} (hexp : ∀ x : H, x ^ m = 1) (hcop : Nat.Coprime m (Nat.card F)) :
    IsModularLattice (GroupTopologyLattice (H × F)) := by
  have _ : IsModularLattice (GroupTopologyLattice H × GroupTopologyLattice F) :=
    Order.isModularLattice_prod (GroupTopologyLattice H) (GroupTopologyLattice F)
  exact OrderIso.isModularLattice (prodOrderIsoOfCoprime hexp hcop)

end CoprimeProductDecomposition

section NilpotentAndTorsionWitnesses

private lemma pow_eq_one_multiplicative_directSum_zmod (p : ℕ)
    (x : Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod p))) : x ^ p = 1 := by
  change Multiplicative.ofAdd (p • Multiplicative.toAdd x) = Multiplicative.ofAdd 0
  congr 1
  ext i
  change (p • Multiplicative.toAdd x) i = 0
  have hnsmul : ∀ k : ℕ, (k • Multiplicative.toAdd x) i = k • (Multiplicative.toAdd x i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, DirectSum.add_apply, ih]
  rw [hnsmul p, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The dihedral group `DihedralGroup 4` of order `8 = 2 ^ 3` is nilpotent. -/
theorem DihedralGroup.isNilpotent_four : Group.IsNilpotent (DihedralGroup 4) :=
  (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; decide)).isNilpotent

/-- Explicit countably infinite non-abelian nilpotent group
$(\bigoplus_\omega \mathbb{Z}(3)) \times D_4$ whose lattice of group topologies is modular. -/
abbrev ModularNilpotentWitness : Type :=
  Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3)) × DihedralGroup 4

namespace ModularNilpotentWitness

/-- `ModularNilpotentWitness` is countable. -/
theorem countable : Countable ModularNilpotentWitness := by
  have hds : Countable (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3)) :=
    inferInstanceAs (Countable (Π₀ _ : ℕ, ZMod 3))
  have hm : Countable (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3))) :=
    Multiplicative.toAdd.injective.countable
  infer_instance

/-- `ModularNilpotentWitness` is infinite. -/
theorem infinite : Infinite ModularNilpotentWitness := by
  have hds : Infinite (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3)) :=
    inferInstanceAs (Infinite (Π₀ _ : ℕ, ZMod 3))
  have hm : Infinite (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3))) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  infer_instance

/-- `ModularNilpotentWitness` is non-abelian. -/
theorem exists_mul_ne : ∃ g h : ModularNilpotentWitness, g * h ≠ h * g := by
  refine ⟨(1, DihedralGroup.r 1), (1, DihedralGroup.sr 0), ?_⟩
  intro heq
  have h2 := congrArg Prod.snd heq
  simp only [Prod.mk_mul_mk, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add]
    at h2
  revert h2
  decide

/-- On `ModularNilpotentWitness`, the cubing map $g \mapsto g^3$ does not preserve multiplication.
-/
theorem exists_mul_pow_three_ne :
    ∃ g₁ g₂ : ModularNilpotentWitness, (g₁ * g₂) ^ 3 ≠ g₁ ^ 3 * g₂ ^ 3 := by
  refine ⟨(1, DihedralGroup.sr 0), (1, DihedralGroup.sr 1), ?_⟩
  intro heq
  have h2 := congrArg Prod.snd heq
  simp only [Prod.mk_mul_mk, one_mul, DihedralGroup.sr_mul_sr, sub_zero, pow_succ, pow_zero] at h2
  revert h2
  decide

/-- `ModularNilpotentWitness` is nilpotent. -/
theorem isNilpotent : Group.IsNilpotent ModularNilpotentWitness := by
  have _ : Group.IsNilpotent (DihedralGroup 4) := DihedralGroup.isNilpotent_four
  infer_instance

/-- The lattice of group topologies on `ModularNilpotentWitness` is modular. -/
theorem isModularLattice : IsModularLattice (GroupTopologyLattice ModularNilpotentWitness) := by
  have _ : IsModularLattice (GroupTopologyLattice
      (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 3)))) := isModularLattice_of_commGroup _
  exact isModularLattice_prod_of_coprime (pow_eq_one_multiplicative_directSum_zmod 3)
    (by rw [DihedralGroup.nat_card]; decide)

end ModularNilpotentWitness

/-- There exists a countably infinite non-abelian nilpotent group `G` whose lattice of group
topologies `GroupTopologyLattice G` is modular. -/
theorem exists_countable_infinite_noncomm_isNilpotent_isModularLattice :
    ∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ (∃ x y : G, x * y ≠ y * x) ∧
      Group.IsNilpotent G ∧ IsModularLattice (GroupTopologyLattice G) :=
  ⟨ModularNilpotentWitness, inferInstance, ModularNilpotentWitness.countable,
    ModularNilpotentWitness.infinite, ModularNilpotentWitness.exists_mul_ne,
    ModularNilpotentWitness.isNilpotent, ModularNilpotentWitness.isModularLattice⟩

/-- The symmetric group `Equiv.Perm (Fin 3)` ($S_3$) is not nilpotent. -/
theorem not_isNilpotent_perm_fin_three : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro hnil
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ_ord : orderOf σ = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hτ_ord : orderOf τ = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have hcomm : Commute σ τ :=
    Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hσ_ord, hτ_ord]; decide)
  have hne : σ * τ ≠ τ * σ := by decide
  exact hne hcomm

/-- There exists a finite non-nilpotent group (`Equiv.Perm (Fin 3)`) whose lattice of group
topologies is modular. -/
theorem exists_finite_not_isNilpotent_isModularLattice :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ Group.IsNilpotent G ∧
      IsModularLattice (GroupTopologyLattice G) :=
  ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, not_isNilpotent_perm_fin_three, inferInstance⟩

/-- Explicit countably infinite torsion non-nilpotent group
$(\bigoplus_\omega \mathbb{Z}(5)) \times S_3$ whose lattice of group topologies is modular. -/
abbrev ModularTorsionNonNilpotentWitness : Type :=
  Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5)) × Equiv.Perm (Fin 3)

namespace ModularTorsionNonNilpotentWitness

/-- `ModularTorsionNonNilpotentWitness` is countable. -/
theorem countable : Countable ModularTorsionNonNilpotentWitness := by
  have hds : Countable (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5)) :=
    inferInstanceAs (Countable (Π₀ _ : ℕ, ZMod 5))
  have hm : Countable (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5))) :=
    Multiplicative.toAdd.injective.countable
  infer_instance

/-- `ModularTorsionNonNilpotentWitness` is infinite. -/
theorem infinite : Infinite ModularTorsionNonNilpotentWitness := by
  have : Fact (1 < 5) := ⟨by decide⟩
  have hds : Infinite (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5)) :=
    inferInstanceAs (Infinite (Π₀ _ : ℕ, ZMod 5))
  have hm : Infinite (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5))) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  infer_instance

/-- Every element of `ModularTorsionNonNilpotentWitness` has finite order (`IsMulTorsion`). -/
theorem isMulTorsion : IsMulTorsion ModularTorsionNonNilpotentWitness := by
  rintro ⟨x, σ⟩
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨5 * Nat.card (Equiv.Perm (Fin 3)),
    Nat.mul_pos (by omega) Nat.card_pos, ?_⟩
  have hσ : σ ^ Nat.card (Equiv.Perm (Fin 3)) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard σ)
  rw [Prod.pow_def, pow_mul, pow_eq_one_multiplicative_directSum_zmod 5 x, one_pow,
    mul_comm 5, pow_mul, hσ, one_pow]
  rfl

/-- `ModularTorsionNonNilpotentWitness` is not nilpotent. -/
theorem not_isNilpotent : ¬ Group.IsNilpotent ModularTorsionNonNilpotentWitness := by
  intro hnil
  let σ : ModularTorsionNonNilpotentWitness := (1, Equiv.swap 0 1)
  let τ : ModularTorsionNonNilpotentWitness := (1, Equiv.swap 0 1 * Equiv.swap 1 2)
  have hσ_ord : orderOf σ = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [Prod.pow_def, one_pow]; exact Prod.ext rfl (by decide)
    · intro h; have h2 := congrArg Prod.snd h; revert h2; decide
  have hτ_ord : orderOf τ = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · rw [Prod.pow_def, one_pow]; exact Prod.ext rfl (by decide)
    · intro h; have h2 := congrArg Prod.snd h; revert h2; decide
  have hcomm : Commute σ τ :=
    Group.IsNilpotent.commute_of_orderOf_coprime (by rw [hσ_ord, hτ_ord]; decide)
  have hne : σ * τ ≠ τ * σ := by
    intro h; have h2 := congrArg Prod.snd h; revert h2; decide
  exact hne hcomm

/-- The lattice of group topologies on `ModularTorsionNonNilpotentWitness` is modular. -/
theorem isModularLattice :
    IsModularLattice (GroupTopologyLattice ModularTorsionNonNilpotentWitness) := by
  have _ : IsModularLattice (GroupTopologyLattice
      (Multiplicative (DirectSum ℕ (fun _ : ℕ ↦ ZMod 5)))) := isModularLattice_of_commGroup _
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  exact isModularLattice_prod_of_coprime (pow_eq_one_multiplicative_directSum_zmod 5)
    (by rw [hcard]; decide)

end ModularTorsionNonNilpotentWitness

/-- There exists a countably infinite torsion non-nilpotent group `G` whose lattice of group
topologies `GroupTopologyLattice G` is modular. -/
theorem exists_countable_infinite_isMulTorsion_not_isNilpotent_isModularLattice :
    ∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧ IsMulTorsion G ∧
      ¬ Group.IsNilpotent G ∧ IsModularLattice (GroupTopologyLattice G) :=
  ⟨ModularTorsionNonNilpotentWitness, inferInstance, ModularTorsionNonNilpotentWitness.countable,
    ModularTorsionNonNilpotentWitness.infinite, ModularTorsionNonNilpotentWitness.isMulTorsion,
    ModularTorsionNonNilpotentWitness.not_isNilpotent,
    ModularTorsionNonNilpotentWitness.isModularLattice⟩

end NilpotentAndTorsionWitnesses
end GroupTopologyLattice

end Papers.arxiv_2310_08269
