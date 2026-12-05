module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02303.Defs
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Structural Properties of Virtually `ℤ` Groups

Characterizations and subgroup permanence results for virtually `ℤ` groups (`IsVirtuallyZ`) used
in the formalization of Liran Ron-George and Ariel Yadin, *Groups with finitely many Busemann
points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`). All declarations are proved
under standard Lean axioms inside `namespace Papers.«arxiv-2305.02303»`.

## Main declarations

- `Papers.«arxiv-2305.02303».isVirtuallyZ_iff_exists_infinite_isCyclic`: equivalence between
  `IsVirtuallyZ G` and having an infinite cyclic finite-index subgroup.
- `Papers.«arxiv-2305.02303».isVirtuallyZ_iff_infinite_and_isVirtuallyCyclic`: equivalence
  between `IsVirtuallyZ G` and `Infinite G ∧ IsVirtuallyCyclic G`.
- `Papers.«arxiv-2305.02303».IsVirtuallyZ.infinite`,
  `Papers.«arxiv-2305.02303».IsVirtuallyZ.isVirtuallyCyclic`,
  `Papers.«arxiv-2305.02303».IsVirtuallyZ.fg`: infiniteness, virtual cyclicity, and finite
  generation of virtually `ℤ` groups.
- `Papers.«arxiv-2305.02303».IsVirtuallyZ.of_finiteIndex`: upward permanence from a finite-index
  virtually `ℤ` subgroup.
- `Papers.«arxiv-2305.02303».IsVirtuallyZ.finiteIndex_of_infinite_subgroup`: every infinite subgroup
  of a virtually `ℤ` group has finite index.
- `Papers.«arxiv-2305.02303».isVirtuallyZ_dihedralGroup_zero`: the infinite dihedral group
  `DihedralGroup 0` is virtually `ℤ`.
-/

public section

namespace Papers.arxiv_2305_02303

open Group

section VirtuallyZ

/-- A group `G` is virtually `ℤ` if and only if `G` has a finite-index subgroup that is cyclic
and infinite. -/
theorem isVirtuallyZ_iff_exists_infinite_isCyclic {G : Type*} [Group G] :
    IsVirtuallyZ G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsCyclic H ∧ Infinite H := by
  rw [isVirtuallyZ_iff]
  exact ⟨fun ⟨H, hFI, ⟨e⟩⟩ ↦ ⟨H, hFI, isCyclic_of_surjective e.symm e.symm.surjective,
      e.symm.toEquiv.infinite_iff.mp inferInstance⟩,
    fun ⟨H, hFI, _, _⟩ ↦ ⟨H, hFI, ⟨intCyclicMulEquiv.symm⟩⟩⟩

/-- A group `G` is virtually `ℤ` if and only if `G` is infinite and virtually cyclic. -/
theorem isVirtuallyZ_iff_infinite_and_isVirtuallyCyclic {G : Type*} [Group G] :
    IsVirtuallyZ G ↔ Infinite G ∧ IsVirtuallyCyclic G := by
  rw [isVirtuallyZ_iff_exists_infinite_isCyclic]
  refine ⟨fun ⟨H, hFI, hCyc, hInf⟩ ↦
      ⟨Infinite.of_injective _ H.subtype_injective, ⟨H, hCyc, hFI⟩⟩,
    fun ⟨hInfG, hVC⟩ ↦ ?_⟩
  obtain ⟨H, hCyc, hFI⟩ := IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  refine ⟨H, hFI, hCyc, ?_⟩
  by_contra hFin
  rw [not_infinite_iff_finite] at hFin
  have hG_ne : Nat.card G ≠ 0 := by
    rw [← H.card_mul_index]
    exact mul_ne_zero Nat.card_pos.ne' hFI.index_ne_zero
  exact @not_finite G hInfG (Nat.finite_of_card_ne_zero hG_ne)

/-- Every virtually `ℤ` group is infinite. -/
theorem IsVirtuallyZ.infinite {G : Type*} [Group G] (h : IsVirtuallyZ G) : Infinite G :=
  (isVirtuallyZ_iff_infinite_and_isVirtuallyCyclic.mp h).1

/-- Every virtually `ℤ` group is virtually cyclic. -/
theorem IsVirtuallyZ.isVirtuallyCyclic {G : Type*} [Group G] (h : IsVirtuallyZ G) :
    IsVirtuallyCyclic G :=
  (isVirtuallyZ_iff_infinite_and_isVirtuallyCyclic.mp h).2

/-- Every virtually `ℤ` group is finitely generated. -/
theorem IsVirtuallyZ.fg {G : Type*} [Group G] (h : IsVirtuallyZ G) : Group.FG G := by
  obtain ⟨H, hFI, ⟨e⟩⟩ := isVirtuallyZ_iff.mp h
  have hH_fg : Group.FG H := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  choose s hs using QuotientGroup.mk_surjective (s := H)
  obtain ⟨SH, hSH, hfinSH⟩ := Group.fg_iff.mp hH_fg
  refine Group.fg_iff.mpr ⟨(H.subtype '' SH) ∪ Set.range s, eq_top_iff.mpr fun g _ ↦ ?_,
    (hfinSH.image H.subtype).union (Set.finite_range s)⟩
  let L : Subgroup G := Subgroup.closure ((H.subtype '' SH) ∪ Set.range s)
  have hHL : H ≤ L := by
    have hsub : Subgroup.closure SH ≤ L.comap H.subtype :=
      (Subgroup.closure_le _).mpr fun x hx ↦ Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)
    rw [hSH] at hsub
    exact fun y hy ↦ hsub (Subgroup.mem_top (⟨y, hy⟩ : H))
  exact mul_inv_cancel_left (s (g : G ⧸ H)) g ▸ L.mul_mem
    (Subgroup.subset_closure (Or.inr ⟨(g : G ⧸ H), rfl⟩))
    (hHL (QuotientGroup.eq.mp (hs (g : G ⧸ H))))

/-- If a finite-index subgroup `K ≤ G` is virtually `ℤ`, then `G` is virtually `ℤ`. -/
theorem IsVirtuallyZ.of_finiteIndex {G : Type*} [Group G] {K : Subgroup G} [K.FiniteIndex]
    (hK : IsVirtuallyZ K) : IsVirtuallyZ G := by
  obtain ⟨H, hFI, ⟨e⟩⟩ := isVirtuallyZ_iff.mp hK
  let H' : Subgroup G := H.map K.subtype
  have hsub : H'.subgroupOf K = H := by ext x; simp [H', Subgroup.mem_subgroupOf]
  have hH'_fi : H'.FiniteIndex := ⟨fun h0 ↦ by
    have hrel := Subgroup.relIndex_mul_index (Subgroup.map_subtype_le H)
    rw [Subgroup.relIndex, hsub, h0] at hrel
    exact mul_ne_zero hFI.index_ne_zero Subgroup.FiniteIndex.index_ne_zero hrel⟩
  exact isVirtuallyZ_iff.mpr
    ⟨H', hH'_fi, ⟨(H.equivMapOfInjective K.subtype K.subtype_injective).symm.trans e⟩⟩

/-- In a virtually `ℤ` group `G`, every infinite subgroup `N ≤ G` has finite index `[G : N] < ∞`. -/
theorem IsVirtuallyZ.finiteIndex_of_infinite_subgroup {G : Type*} [Group G]
    (hG : IsVirtuallyZ G) (N : Subgroup G) [hInfN : Infinite N] : N.FiniteIndex := by
  obtain ⟨H, hH_fi, ⟨e⟩⟩ := isVirtuallyZ_iff.mp hG
  have hNH_inf : Infinite ↥(H.subgroupOf N) := by
    by_contra hFin
    rw [not_infinite_iff_finite] at hFin
    have hN_ne : Nat.card N ≠ 0 := (H.subgroupOf N).card_mul_index ▸
      mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero
    exact @not_finite ↥N hInfN (Nat.finite_of_card_ne_zero hN_ne)
  let M : Subgroup H := N.subgroupOf H
  have : Infinite ↥M := (Equiv.mk (fun x : ↥(H.subgroupOf N) ↦ (⟨⟨x.1.1, x.2⟩, x.1.2⟩ : ↥M))
    (fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).infinite_iff.mp hNH_inf
  let M' : Subgroup (Multiplicative ℤ) := M.map e.toMonoidHom
  have : Infinite ↥M' :=
    (M.equivMapOfInjective e.toMonoidHom e.injective).toEquiv.infinite_iff.mp ‹Infinite ↥M›
  obtain ⟨⟨z, hzM'⟩, hzne⟩ := exists_ne (1 : ↥M')
  let k : ℤ := Multiplicative.toAdd z
  have hk_ne : k ≠ 0 := fun hk0 ↦ hzne (Subtype.ext (by
    simpa [k] using congrArg Multiplicative.ofAdd hk0))
  have hzpow_fi : (Subgroup.zpowers z).FiniteIndex := by
    have : Finite (Multiplicative ℤ ⧸ Subgroup.zpowers z) :=
      Finite.of_surjective
        (fun i : Fin k.natAbs ↦ QuotientGroup.mk (Multiplicative.ofAdd (i.1 : ℤ))) fun q ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
        let m : ℤ := Multiplicative.toAdd a
        have hr_nonneg : 0 ≤ m % k := Int.emod_nonneg m hk_ne
        have hr_lt : (m % k).toNat < k.natAbs := by
          have hlt := Int.emod_lt_abs m hk_ne
          rw [← Int.natCast_natAbs] at hlt
          omega
        refine ⟨⟨(m % k).toNat, hr_lt⟩, QuotientGroup.eq.mpr (Subgroup.mem_zpowers_iff.mpr ?_)⟩
        refine ⟨m / k, Multiplicative.toAdd.injective ?_⟩
        have hdiv := Int.emod_add_mul_ediv m k
        have hcomm : (m / k) * k = k * (m / k) := mul_comm _ _
        have hr_eq := Int.toNat_of_nonneg hr_nonneg
        change (m / k) * k = -((m % k).toNat : ℤ) + m
        omega
    exact Subgroup.finiteIndex_of_finite_quotient
  have hM'_fi : M'.FiniteIndex := Subgroup.finiteIndex_of_le (Subgroup.zpowers_le.mpr hzM')
  have hM_comap : M = M'.comap e.toMonoidHom := by ext x; simp [M', e.injective.eq_iff]
  have hM_fi : M.FiniteIndex := hM_comap ▸ inferInstance
  have hinf_fi : (N ⊓ H).FiniteIndex := ⟨fun h0 ↦ by
    have hrel := Subgroup.relIndex_mul_index (inf_le_right : N ⊓ H ≤ H)
    have hsub : (N ⊓ H).subgroupOf H = M := by ext x; simp [M, Subgroup.mem_subgroupOf]
    rw [Subgroup.relIndex, hsub, h0] at hrel
    exact mul_ne_zero hM_fi.index_ne_zero hH_fi.index_ne_zero hrel⟩
  exact @Subgroup.finiteIndex_of_le G _ (N ⊓ H) N hinf_fi inf_le_left

/-- The infinite dihedral group `DihedralGroup 0` is a non-abelian virtually `ℤ` group. -/
theorem isVirtuallyZ_dihedralGroup_zero : IsVirtuallyZ (DihedralGroup 0) :=
  isVirtuallyZ_iff_infinite_and_isVirtuallyCyclic.mpr
    ⟨inferInstance, ⟨TauCeti.dihedralRotations 0, TauCeti.isCyclic_dihedralRotations 0,
      inferInstance⟩⟩

end VirtuallyZ

end Papers.arxiv_2305_02303

end
