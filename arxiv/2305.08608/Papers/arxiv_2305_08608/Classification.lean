module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over infinite dihedral group", arXiv:2305.08608, https://arxiv.org/abs/2305.08608, DOI:
   https://doi.org/10.1080/00927872.2024.2302085. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.SchurRing.Abelian
public import PaperLib.Algebra.SchurRing.Stabilizer
public import PaperLib.Algebra.SchurRing.Traditional
public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2305_08608.ClassificationSubcaseThree

/-!
# Classification of Schur Rings over `D_∞` with `⟨z⟩` as an `A`-Subgroup

This module formalizes Theorem 1.2 of `arXiv:2305.08608`: every Schur ring
`A : Algebra.SchurRing F (DihedralGroup 0)` over a characteristic-zero field `F` admitting
`rotSubgroup` as an `A`-subgroup is either the discrete Schur ring `discrete F (DihedralGroup 0)`
or isomorphic (via a shift automorphism when `i = 0`) to the orbit Schur ring
`flipOrbitSchurRing F i` of `Subgroup.zpowers (flipAut i)` for some `i ≠ 0`.

## Main declarations

* `Papers.arxiv_2305_08608.flipPartition`, `Papers.arxiv_2305_08608.flipOrbitSchurRing`,
  `Papers.arxiv_2305_08608.basicSets_flipOrbitSchurRing`,
  `Papers.arxiv_2305_08608.isOrbit_flipOrbitSchurRing`,
  `Papers.arxiv_2305_08608.isASubgroup_rotSubgroup_flipOrbitSchurRing`: identification of the
  flip-pair partition with the orbit Schur ring of `Subgroup.zpowers (flipAut i)`.
* `Papers.arxiv_2305_08608.shiftAut_map_flipPartition`,
  `Papers.arxiv_2305_08608.mapEquiv_shiftAut_flipOrbitSchurRing`: shift transport sending
  parameter `i` to `i + 2 * m` (and in particular `0` to `2 ≠ 0` for `m = 1`).
* `Papers.arxiv_2305_08608.eq_discrete_of_discrete_restrict`: Case 1 (discrete restriction).
* `Papers.arxiv_2305_08608.exists_singleton_refl_iff_even`,
  `Papers.arxiv_2305_08608.unique_nonidentity_singleton_of_even`: Claim 1 of Subcase 2.2 and
  uniqueness of the nonidentity singleton basic set when `i` is even.
* `Papers.arxiv_2305_08608.theorem_1_2_eq`, `Papers.arxiv_2305_08608.theorem_1_2`,
  `Papers.arxiv_2305_08608.theorem_1_2_algEquiv`: Theorem 1.2 in equality, automorphism-transport
  (`i ≠ 0`), and `AlgEquiv` forms.
* `Papers.arxiv_2305_08608.nonvacuity_flip_zero`,
  `Papers.arxiv_2305_08608.nonvacuity_flip_one`: rational non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2305.08608`, lines 276–285, 508–604,
  704–715): Theorem `\label{1451b}` and its proof (Case 1, Case 2, Subcase 2.1, Subcase 2.2 with
  Claim 1 and the odd-`i` intersection argument, and orbit identification; Subcase 2.3 is imported
  from `ClassificationSubcaseThree.lean`).

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2305_08608

open Algebra.SchurRing MonoidAlgebra DihedralGroup

/-! ### 1. Flip Partitions, Orbit Schur Rings, and Shift Isomorphisms -/

section FlipPartitions

/-- The partition of `DihedralGroup 0` into finite subsets `{rotGen ^ j * reflGen,
rotGen ^ (i - j) * reflGen}` on reflections and `{rotGen ^ j, rotGen ^ (-j)}` on rotations. -/
def flipPartition (i : ℤ) : Set (Finset (DihedralGroup 0)) :=
  Set.range (fun j : ℤ ↦ ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
    Finset (DihedralGroup 0))) ∪
  Set.range (fun j : ℤ ↦ ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)))

/-- Definitional unfolding of `flipPartition`. -/
theorem flipPartition_def (i : ℤ) :
    flipPartition i =
      Set.range (fun j : ℤ ↦ ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
        Finset (DihedralGroup 0))) ∪
      Set.range (fun j : ℤ ↦ ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0))) := by
  rfl

/-- Membership characterization for `flipPartition`. -/
@[simp]
theorem mem_flipPartition {i : ℤ} {D : Finset (DihedralGroup 0)} :
    D ∈ flipPartition i ↔
      (∃ j : ℤ, ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
        Finset (DihedralGroup 0)) = D) ∨
      (∃ j : ℤ, ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)) = D) := by
  rfl

/-- The orbit Schur ring over `DihedralGroup 0` associated to `Subgroup.zpowers (flipAut i)`. -/
noncomputable def flipOrbitSchurRing (F : Type*) [Field F] (i : ℤ) :
    Algebra.SchurRing F (DihedralGroup 0) :=
  have _ := finite_zpowers_flipAut i
  orbit F (Subgroup.zpowers (flipAut i))

/-- Definitional unfolding of `flipOrbitSchurRing`. -/
theorem flipOrbitSchurRing_def (F : Type*) [Field F] (i : ℤ) :
    flipOrbitSchurRing F i =
      have _ := finite_zpowers_flipAut i
      orbit F (Subgroup.zpowers (flipAut i)) := by
  rfl

private lemma orbit_zpowers_flipAut_refl_finset (i j : ℤ) (h : DihedralGroup 0) :
    (∃ σ ∈ Subgroup.zpowers (flipAut i), σ (rotGen ^ j * reflGen) = h) ↔
      h ∈ ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} : Finset (DihedralGroup 0)) := by
  have hset := Set.ext_iff.mp (orbit_zpowers_flipAut_refl i j) h
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton] at hset ⊢
  exact hset

private lemma orbit_zpowers_flipAut_rot_finset (i j : ℤ) (h : DihedralGroup 0) :
    (∃ σ ∈ Subgroup.zpowers (flipAut i), σ (rotGen ^ j) = h) ↔
      h ∈ ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)) := by
  have hset := Set.ext_iff.mp (orbit_zpowers_flipAut_rotGen_zpow i j) h
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton] at hset ⊢
  exact hset

/-- The basic sets of `flipOrbitSchurRing F i` equal `flipPartition i`. -/
@[simp]
theorem basicSets_flipOrbitSchurRing (F : Type*) [Field F] (i : ℤ) :
    (flipOrbitSchurRing F i).basicSets = flipPartition i := by
  have _ := finite_zpowers_flipAut i
  ext D
  rw [flipOrbitSchurRing_def, mem_orbit_basicSets, mem_flipPartition]
  constructor
  · rintro ⟨g, hg⟩
    rcases eq_rotGen_zpow_or_refl g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inr ⟨j,
        Finset.ext fun h ↦ (orbit_zpowers_flipAut_rot_finset i j h).symm.trans (hg h).symm⟩
    · exact Or.inl ⟨j,
        Finset.ext fun h ↦ (orbit_zpowers_flipAut_refl_finset i j h).symm.trans (hg h).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨rotGen ^ j * reflGen, fun h ↦ (orbit_zpowers_flipAut_refl_finset i j h).symm⟩
    · exact ⟨rotGen ^ j, fun h ↦ (orbit_zpowers_flipAut_rot_finset i j h).symm⟩

/-- Every `flipOrbitSchurRing F i` is an orbit Schur ring. -/
theorem isOrbit_flipOrbitSchurRing (F : Type*) [Field F] (i : ℤ) :
    (flipOrbitSchurRing F i).IsOrbit :=
  have _ := finite_zpowers_flipAut i
  isOrbit_orbit F (Subgroup.zpowers (flipAut i))

/-- `rotSubgroup` is an `A`-subgroup of `flipOrbitSchurRing F i`. -/
theorem isASubgroup_rotSubgroup_flipOrbitSchurRing (F : Type*) [Field F] (i : ℤ) :
    (flipOrbitSchurRing F i).IsASubgroup rotSubgroup := by
  rw [isASubgroup_iff_forall_mem_basicSets]
  intro D hD ⟨g, hgD, hgZ⟩
  rw [basicSets_flipOrbitSchurRing, mem_flipPartition] at hD
  rcases hD with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hgD
    rcases hgD with rfl | rfl <;> exact refl_notMem_rotSubgroup _ hgZ
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact rotGen_zpow_mem_rotSubgroup _

private lemma shiftAut_map_reflPair (m j k : ℤ) :
    ({rotGen ^ j * reflGen, rotGen ^ k * reflGen} : Finset (DihedralGroup 0)).map
        (shiftAut m).toEquiv.toEmbedding =
      {rotGen ^ (j + m) * reflGen, rotGen ^ (k + m) * reflGen} := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨a, rfl | rfl, rfl⟩; exacts [Or.inl (shiftAut_refl m j),
      Or.inr (shiftAut_refl m k)],
    by rintro (rfl | rfl); exacts [⟨rotGen ^ j * reflGen, Or.inl rfl, shiftAut_refl m j⟩,
      ⟨rotGen ^ k * reflGen, Or.inr rfl, shiftAut_refl m k⟩]⟩

private lemma shiftAut_map_rotPair (m j : ℤ) :
    ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)).map
        (shiftAut m).toEquiv.toEmbedding =
      {rotGen ^ j, rotGen ^ (-j)} := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro ⟨a, rfl | rfl, rfl⟩; exacts [Or.inl (shiftAut_rotGen_zpow m j),
      Or.inr (shiftAut_rotGen_zpow m (-j))],
    by rintro (rfl | rfl); exacts [⟨rotGen ^ j, Or.inl rfl, shiftAut_rotGen_zpow m j⟩,
      ⟨rotGen ^ (-j), Or.inr rfl, shiftAut_rotGen_zpow m (-j)⟩]⟩

/-- Transporting `flipPartition i` along `shiftAut m` yields `flipPartition (i + 2 * m)`. -/
theorem shiftAut_map_flipPartition (m i : ℤ) :
    (fun D : Finset (DihedralGroup 0) ↦ D.map (shiftAut m).toEquiv.toEmbedding) ''
        flipPartition i =
      flipPartition (i + 2 * m) := by
  ext D
  simp only [Set.mem_image, mem_flipPartition]
  constructor
  · rintro ⟨B, ⟨j, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · refine Or.inl ⟨j + m, ?_⟩
      rw [shiftAut_map_reflPair, show i - j + m = i + 2 * m - (j + m) by ring]
    · exact Or.inr ⟨j, (shiftAut_map_rotPair m j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨{rotGen ^ (j - m) * reflGen, rotGen ^ (i - (j - m)) * reflGen},
        Or.inl ⟨j - m, rfl⟩, ?_⟩
      rw [shiftAut_map_reflPair, sub_add_cancel, show i - (j - m) + m = i + 2 * m - j by ring]
    · exact ⟨{rotGen ^ j, rotGen ^ (-j)}, Or.inr ⟨j, rfl⟩, shiftAut_map_rotPair m j⟩

/-- Transporting `flipOrbitSchurRing F i` along `shiftAut m` yields
`flipOrbitSchurRing F (i + 2 * m)`. -/
theorem mapEquiv_shiftAut_flipOrbitSchurRing (F : Type*) [Field F] (m i : ℤ) :
    mapEquiv (shiftAut m) (flipOrbitSchurRing F i) = flipOrbitSchurRing F (i + 2 * m) := by
  refine Algebra.SchurRing.ext ?_
  ext D
  rw [mem_mapEquiv_basicSets, basicSets_flipOrbitSchurRing, basicSets_flipOrbitSchurRing]
  constructor
  · intro hD
    have hmem : (D.map (shiftAut m : DihedralGroup 0 ≃ DihedralGroup 0).symm.toEmbedding).map
        (shiftAut m).toEquiv.toEmbedding ∈ flipPartition (i + 2 * m) :=
      (shiftAut_map_flipPartition m i) ▸ ⟨_, hD, rfl⟩
    have hEq : (D.map (shiftAut m : DihedralGroup 0 ≃ DihedralGroup 0).symm.toEmbedding).map
        (shiftAut m).toEquiv.toEmbedding = D := by ext x; simp
    rwa [hEq] at hmem
  · intro hD
    rw [← shiftAut_map_flipPartition m i] at hD
    obtain ⟨B, hB, rfl⟩ := hD
    have hEq : (B.map (shiftAut m).toEquiv.toEmbedding).map
        (shiftAut m : DihedralGroup 0 ≃ DihedralGroup 0).symm.toEmbedding = B := by ext x; simp
    rwa [hEq]

private lemma domCongr_eq_mapDomain {F G₁ G₂ : Type*} [Field F] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (α : MonoidAlgebra F G₁) :
    MonoidAlgebra.domCongr F F e α = MonoidAlgebra.mapDomain e α := by
  ext g
  rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_mapDomain]
  simpa using (Finsupp.mapDomain_apply_of_injective e.injective α.coeff (e.symm g)).symm

private noncomputable def algEquivMapEquiv {F G₁ G₂ : Type*} [Field F] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (A : Algebra.SchurRing F G₁) :
    A.toSubalgebra ≃ₐ[F] (mapEquiv e A).toSubalgebra where
  toFun α := ⟨MonoidAlgebra.domCongr F F e α.1, by
    rw [mem_toSubalgebra, mem_mapEquiv_iff, ← domCongr_eq_mapDomain]
    have hcomp : MonoidAlgebra.domCongr F F e.symm (MonoidAlgebra.domCongr F F e α.1) = α.1 := by
      ext g; simp [MonoidAlgebra.coeff_domCongr]
    exact hcomp.symm ▸ (mem_toSubalgebra A).mp α.2⟩
  invFun β := ⟨MonoidAlgebra.domCongr F F e.symm β.1, by
    rw [mem_toSubalgebra, domCongr_eq_mapDomain]
    exact (mem_mapEquiv_iff e A β.1).mp ((mem_toSubalgebra (mapEquiv e A)).mp β.2)⟩
  left_inv α := Subtype.ext (by ext g; simp [MonoidAlgebra.coeff_domCongr])
  right_inv β := Subtype.ext (by ext g; simp [MonoidAlgebra.coeff_domCongr])
  map_mul' α₁ α₂ := Subtype.ext (map_mul (MonoidAlgebra.domCongr F F e) α₁.1 α₂.1)
  map_add' α₁ α₂ := Subtype.ext (map_add (MonoidAlgebra.domCongr F F e) α₁.1 α₂.1)
  commutes' r := Subtype.ext ((MonoidAlgebra.domCongr F F e).commutes r)

end FlipPartitions

/-! ### 2. Restriction Dichotomy, Case 1, Subcase 2.1, and Subcase 2.2 -/

section Cases

private lemma eq_of_basicSet_eq {F G : Type*} [Field F] [Group G]
    {A B : Algebra.SchurRing F G} (h : ∀ g : G, A.basicSet g = B.basicSet g) : A = B := by
  refine Algebra.SchurRing.ext (Set.ext fun D ↦ ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩)
  · obtain ⟨g, hg⟩ := A.nonempty_of_mem D hD
    exact (A.basicSet_eq_of_mem hD hg).symm ▸ h g ▸ B.basicSet_mem g
  · obtain ⟨g, hg⟩ := B.nonempty_of_mem D hD
    exact (B.basicSet_eq_of_mem hD hg).symm ▸ (h g).symm ▸ A.basicSet_mem g

private lemma restrict_rotSubgroup_cases {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup) :
    (∀ k : ℤ, A.basicSet (rotGen ^ k) = {rotGen ^ k}) ∨
      (∀ k : ℤ, A.basicSet (rotGen ^ k) = {rotGen ^ k, rotGen ^ (-k)}) := by
  let z : rotSubgroup := ⟨rotGen, rotGen_mem_rotSubgroup⟩
  have hz_gen : Subgroup.zpowers z = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro ⟨g, hg⟩ _
    obtain ⟨i, rfl⟩ := mem_rotSubgroup_iff.mp hg
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, Subtype.ext rfl⟩
  have hz_inf : ¬ IsOfFinOrder z := by
    intro hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow' : rotGen ^ n = 1 := congrArg Subtype.val hpow
    rw [← zpow_natCast] at hpow'
    exact not_isOfFinOrder_rotGen_zpow one_ne_zero
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using hpow'⟩)
  rcases (A.restrict hZ).schurRing_infiniteCyclic_dichotomy hz_gen hz_inf with hdisc | hsym
  · left; intro k
    have hmap := A.restrict_basicSet hZ (z ^ k)
    rw [hdisc k] at hmap; simpa [z] using hmap.symm
  · right; intro k
    have hmap := A.restrict_basicSet hZ (z ^ k)
    rw [hsym k] at hmap
    have hinv : ((z ^ k)⁻¹ : rotSubgroup).1 = rotGen ^ (-k) := by simp [z, zpow_neg]
    simpa [z, hinv] using hmap.symm

/-- **Case 1** of Theorem 1.2: if every basic set `A.basicSet (rotGen ^ k)` is `{rotGen ^ k}` and
`rotSubgroup` is an `A`-subgroup, then `A = discrete F (DihedralGroup 0)`. -/
theorem eq_discrete_of_discrete_restrict {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup)
    (hDisc : ∀ k : ℤ, A.basicSet (rotGen ^ k) = {rotGen ^ k}) :
    A = discrete F (DihedralGroup 0) := by
  refine eq_of_basicSet_eq fun g ↦ ?_
  rw [discrete_basicSet]
  rcases eq_rotGen_zpow_or_refl g with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact hDisc j
  · refine Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr (A.mem_basicSet_self _))
    rw [Finset.mem_singleton]
    by_contra hne
    have hx_notZ : x ∉ rotSubgroup := fun hxZ ↦
      refl_notMem_rotSubgroup j (hZ x hxZ (A.mem_basicSet_comm.mp hx))
    obtain ⟨i, rfl⟩ := notMem_rotSubgroup_iff.mp hx_notZ
    have hij : i - j ≠ 0 := fun h0 ↦ hne (by have : i = j := sub_eq_zero.mp h0; subst this; rfl)
    have hsing : ({rotGen ^ (i - j)} : Finset (DihedralGroup 0)) ∈ A.basicSets :=
      hDisc (i - j) ▸ A.basicSet_mem (rotGen ^ (i - j))
    have hmul := A.basicSet_mul_left_of_singleton hsing (rotGen ^ j * reflGen)
    have hprod_eq : rotGen ^ (i - j) * (rotGen ^ j * reflGen) = rotGen ^ i * reflGen := by
      rw [rotGen_zpow_mul_refl_mul, sub_add_cancel]
    have hbasic_eq : A.basicSet (rotGen ^ (i - j) * (rotGen ^ j * reflGen)) =
        A.basicSet (rotGen ^ j * reflGen) :=
      A.basicSet_eq_of_mem (A.basicSet_mem (rotGen ^ j * reflGen)) (hprod_eq ▸ hx)
    have hstab : rotGen ^ (i - j) ∈ finsetLeftStabilizer (A.basicSet (rotGen ^ j * reflGen)) := by
      rw [mem_finsetLeftStabilizer]; intro y hy
      have hy' : rotGen ^ (i - j) * y ∈
          (A.basicSet (rotGen ^ j * reflGen)).map (Equiv.mulLeft (rotGen ^ (i - j))).toEmbedding :=
        Finset.mem_map.mpr ⟨y, hy, rfl⟩
      rwa [← hmul, hbasic_eq] at hy'
    have _ : Finite (finsetLeftStabilizer (A.basicSet (rotGen ^ j * reflGen))) :=
      finite_finsetLeftStabilizer (A.basicSet_nonempty (rotGen ^ j * reflGen))
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (⟨rotGen ^ (i - j), hstab⟩ :
        finsetLeftStabilizer (A.basicSet (rotGen ^ j * reflGen))))
    exact not_isOfFinOrder_rotGen_zpow hij
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val hpow⟩)

private lemma eq_flipOrbitSchurRing_of_mem_reflPairs {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hRefl : ∀ j : ℤ, ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
      Finset (DihedralGroup 0)) ∈ A.basicSets) :
    A = flipOrbitSchurRing F i := by
  refine Algebra.SchurRing.ext ?_
  rw [basicSets_flipOrbitSchurRing]
  have hsub : flipPartition i ⊆ A.basicSets := by
    rintro D hD
    rw [mem_flipPartition] at hD
    rcases hD with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hRefl j
    · exact hSym j
  refine Set.Subset.antisymm (fun D hD ↦ ?_) hsub
  obtain ⟨g, hgD⟩ := A.nonempty_of_mem D hD
  rcases eq_rotGen_zpow_or_refl g with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hB : ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)) ∈ flipPartition i :=
      mem_flipPartition.mpr (Or.inr ⟨j, rfl⟩)
    have hEq : D = {rotGen ^ j, rotGen ^ (-j)} :=
      (A.basicSet_eq_of_mem hD hgD).symm.trans
        (A.basicSet_eq_of_mem (hsub hB) (Finset.mem_insert_self _ _))
    exact hEq ▸ hB
  · have hB : ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} : Finset (DihedralGroup 0)) ∈
        flipPartition i :=
      mem_flipPartition.mpr (Or.inl ⟨j, rfl⟩)
    have hEq : D = {rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :=
      (A.basicSet_eq_of_mem hD hgD).symm.trans
        (A.basicSet_eq_of_mem (hsub hB) (Finset.mem_insert_self _ _))
    exact hEq ▸ hB

private lemma eq_flipOrbitSchurRing_zero_of_card_eq_one {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    (hCard : (A.basicSet reflGen).card = 1) :
    A = flipOrbitSchurRing F 0 := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCard
  have hrefl_mem : reflGen ∈ ({a} : Finset (DihedralGroup 0)) := ha ▸ A.mem_basicSet_self reflGen
  have ha_eq : a = reflGen := (Finset.mem_singleton.mp hrefl_mem).symm
  have hsing : ({reflGen} : Finset (DihedralGroup 0)) ∈ A.basicSets := by
    rw [← ha_eq, ← ha]
    exact A.basicSet_mem reflGen
  have hRefl : ∀ j : ℤ, ({rotGen ^ j * reflGen, rotGen ^ (0 - j) * reflGen} :
      Finset (DihedralGroup 0)) ∈ A.basicSets := by
    intro j
    have hmul := A.mul_right_mem_basicSets_of_singleton hsing (hSym j)
    have hEq : ({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)).map
          (Equiv.mulRight reflGen).toEmbedding =
        {rotGen ^ j * reflGen, rotGen ^ (0 - j) * reflGen} := by
      ext g
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert,
        Finset.mem_singleton, zero_sub]
      constructor
      · rintro ⟨x, rfl | rfl, hx⟩
        · exact Or.inl (by simpa using hx.symm)
        · exact Or.inr (by simpa using hx.symm)
      · rintro (rfl | rfl)
        · exact ⟨rotGen ^ j, Or.inl rfl, rfl⟩
        · exact ⟨rotGen ^ (-j), Or.inr rfl, rfl⟩
    exact hEq ▸ hmul
  exact eq_flipOrbitSchurRing_of_mem_reflPairs A hSym hRefl

private lemma eq_half_of_singleton_refl_mem {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i i₀ : ℤ} (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen})
    (hi₀ : i₀ ≠ 0) (hSing : ({rotGen ^ i₀ * reflGen} : Finset (DihedralGroup 0)) ∈ A.basicSets) :
    i = 2 * i₀ := by
  have hmul := A.mul_left_mem_basicSets_of_singleton hSing (hSym i₀)
  have hEq : ({rotGen ^ i₀, rotGen ^ (-i₀)} : Finset (DihedralGroup 0)).map
        (Equiv.mulLeft (rotGen ^ i₀ * reflGen)).toEmbedding =
      {reflGen, rotGen ^ (2 * i₀) * reflGen} := by
    ext g
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
    have h1 : (Equiv.mulLeft (rotGen ^ i₀ * reflGen)) (rotGen ^ i₀) = reflGen := by
      change (rotGen ^ i₀ * reflGen) * rotGen ^ i₀ = reflGen
      rw [refl_mul_rotGen_zpow, sub_self, zpow_zero, one_mul]
    have h2 : (Equiv.mulLeft (rotGen ^ i₀ * reflGen)) (rotGen ^ (-i₀)) =
        rotGen ^ (2 * i₀) * reflGen := by
      change (rotGen ^ i₀ * reflGen) * rotGen ^ (-i₀) = rotGen ^ (2 * i₀) * reflGen
      rw [refl_mul_rotGen_zpow, sub_neg_eq_add, two_mul]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exacts [Or.inl h1, Or.inr h2],
      by rintro (rfl | rfl); exacts [⟨rotGen ^ i₀, Or.inl rfl, h1⟩, ⟨rotGen ^ (-i₀), Or.inr rfl,
        h2⟩]⟩
  rw [hEq] at hmul
  have hD_eq : ({reflGen, rotGen ^ (2 * i₀) * reflGen} : Finset (DihedralGroup 0)) =
      {reflGen, rotGen ^ i * reflGen} := by
    rw [← hD]
    exact A.basicSet_eq_of_mem hmul (Finset.mem_insert_self _ _) |>.symm
  have h2i₀ : rotGen ^ (2 * i₀) * reflGen ∈ ({reflGen, rotGen ^ i * reflGen} :
      Finset (DihedralGroup 0)) := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2i₀
  rcases h2i₀ with h0 | hi_eq
  · exfalso
    have h0' : 2 * i₀ = 0 := refl_inj.mp (by simpa using h0)
    omega
  · exact (refl_inj.mp hi_eq).symm

private lemma singleton_half_mem_of_even {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen})
    (hEven : Even i) :
    ({rotGen ^ (i / 2) * reflGen} : Finset (DihedralGroup 0)) ∈ A.basicSets := by
  obtain ⟨k, hik⟩ := hEven
  have hi2k : i = 2 * k := by omega
  have hk_div : i / 2 = k := by omega
  have hk0 : k ≠ 0 := by omega
  let α : MonoidAlgebra F (DihedralGroup 0) :=
    simpleQuantity F (A.basicSet reflGen) *
      simpleQuantity F ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0))
  have hα : α ∈ A := A.mul_mem
    (A.simpleQuantity_mem_of_mem_basicSets (A.basicSet_mem reflGen))
    (A.simpleQuantity_mem_of_mem_basicSets (hSym k))
  have hneD : reflGen ≠ rotGen ^ i * reflGen := fun h ↦ by
    have : (0 : ℤ) = i := refl_inj.mp (by simpa using h)
    exact hi this.symm
  have hneC : rotGen ^ k ≠ rotGen ^ (-k) := by
    rw [ne_eq, rotGen_zpow_eq_rotGen_zpow_iff]; omega
  have hα_expand : α =
      single (rotGen ^ (-k) * reflGen) (1 : F) + single (rotGen ^ k * reflGen) 1 +
      (single (rotGen ^ k * reflGen) 1 + single (rotGen ^ (3 * k) * reflGen) 1) := by
    dsimp only [α]
    rw [hD, simpleQuantity_def, simpleQuantity_def, Finset.sum_pair hneD,
      Finset.sum_pair hneC, add_mul, mul_add, mul_add,
      single_mul_single, single_mul_single, single_mul_single, single_mul_single, one_mul]
    rw [show reflGen * rotGen ^ k = rotGen ^ (-k) * reflGen from reflGen_mul_rotGen_zpow k]
    rw [show reflGen * rotGen ^ (-k) = rotGen ^ k * reflGen from by
      rw [reflGen_mul_rotGen_zpow, neg_neg]]
    rw [refl_mul_rotGen_zpow, show i - k = k by omega]
    rw [refl_mul_rotGen_zpow, show i - -k = 3 * k by omega]
  have hlevel : {g : DihedralGroup 0 | α.coeff g = (2 : F)} = {rotGen ^ k * reflGen} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hα_expand, coeff_add, Finsupp.coe_add,
      Pi.add_apply, coeff_single, Finsupp.single_apply]
    by_cases hg : g = rotGen ^ k * reflGen
    · subst hg
      have h1 : rotGen ^ (-k) * reflGen ≠ rotGen ^ k * reflGen := by rw [ne_eq, refl_inj]; omega
      have h2 : rotGen ^ (3 * k) * reflGen ≠ rotGen ^ k * reflGen := by rw [ne_eq, refl_inj]; omega
      simp only [h1, h2, ↓reduceIte, zero_add, add_zero]
      norm_num
    · have h1 : rotGen ^ k * reflGen ≠ g := fun h ↦ hg h.symm
      simp only [h1, ↓reduceIte, add_zero, zero_add]
      have h2 : ¬ (rotGen ^ (-k) * reflGen = g ∧ rotGen ^ (3 * k) * reflGen = g) := by
        rintro ⟨ha, hb⟩
        have hab : -k = 3 * k := refl_inj.mp (ha.trans hb.symm)
        omega
      by_cases ha : rotGen ^ (-k) * reflGen = g <;> by_cases hb : rotGen ^ (3 * k) * reflGen = g
      · exact absurd ⟨ha, hb⟩ h2
      · simp only [ha, hb, ↓reduceIte, add_zero]; norm_num; exact hg
      · simp only [ha, hb, ↓reduceIte, zero_add]; norm_num; exact hg
      · simp only [ha, hb, ↓reduceIte, add_zero]; norm_num; exact hg
  have hASet : A.IsASet ({rotGen ^ k * reflGen} : Set (DihedralGroup 0)) :=
    hlevel ▸ A.isASet_coeff_eq hα (by norm_num)
  rw [hk_div]
  exact A.singleton_mem_basicSets_of_isASet hASet

/-- **Claim 1** of Subcase 2.2: when `A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen}`
with `i ≠ 0`, there exists a singleton reflection basic set `{rotGen ^ i₀ * reflGen}` (`i₀ ≠ 0`)
iff `Even i`. -/
theorem exists_singleton_refl_iff_even {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen}) :
    (∃ i₀ : ℤ, i₀ ≠ 0 ∧ ({rotGen ^ i₀ * reflGen} : Finset (DihedralGroup 0)) ∈ A.basicSets) ↔
      Even i := by
  constructor
  · rintro ⟨i₀, hi₀, hSing⟩
    exact ⟨i₀, by have := eq_half_of_singleton_refl_mem A hSym hD hi₀ hSing; omega⟩
  · intro hEven
    refine ⟨i / 2, ?_, singleton_half_mem_of_even A hSym hi hD hEven⟩
    obtain ⟨k, rfl⟩ := hEven; omega

/-- Uniqueness of any nonidentity singleton basic set in Subcase 2.2 (forcing it to be
`{rotGen ^ (i / 2) * reflGen}`). -/
theorem unique_nonidentity_singleton_of_even {F : Type*} [Field F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen})
    {C : Finset (DihedralGroup 0)} (hC : C ∈ A.basicSets) (hCard : C.card = 1)
    (hNeOne : C ≠ {1}) :
    C = {rotGen ^ (i / 2) * reflGen} := by
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hCard
  have hgC : ({g} : Finset (DihedralGroup 0)) ∈ A.basicSets := hg ▸ hC
  rcases eq_rotGen_zpow_or_refl g with ⟨k, rfl⟩ | ⟨i₀, rfl⟩
  · by_cases hk : k = 0
    · exfalso; apply hNeOne; rw [hg, hk, zpow_zero]
    · exfalso
      have hEq : ({rotGen ^ k} : Finset (DihedralGroup 0)) = {rotGen ^ k, rotGen ^ (-k)} :=
        (A.basicSet_eq_of_mem hgC (Finset.mem_singleton_self _)).symm.trans
          (A.basicSet_eq_of_mem (hSym k) (Finset.mem_insert_self _ _))
      have hmem : rotGen ^ (-k) ∈ ({rotGen ^ k} : Finset (DihedralGroup 0)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_singleton, rotGen_zpow_eq_rotGen_zpow_iff] at hmem
      omega
  · by_cases hi₀ : i₀ = 0
    · exfalso
      have hEq : ({reflGen} : Finset (DihedralGroup 0)) = A.basicSet reflGen := by
        rw [hi₀, zpow_zero, one_mul] at hgC
        exact (A.basicSet_eq_of_mem hgC (Finset.mem_singleton_self _)).symm
      rw [hD] at hEq
      have hmem : rotGen ^ i * reflGen ∈ ({reflGen} : Finset (DihedralGroup 0)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_singleton] at hmem
      exact hi (refl_inj.mp (by simpa using hmem))
    · have h2i₀ := eq_half_of_singleton_refl_mem A hSym hD hi₀ hgC
      have hEq : i₀ = i / 2 := by omega
      rw [hg, hEq]

private lemma eq_flipOrbitSchurRing_of_even {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen})
    (hEven : Even i) :
    A = flipOrbitSchurRing F i := by
  have hSing := singleton_half_mem_of_even A hSym hi hD hEven
  obtain ⟨k, hik⟩ := hEven
  have hk_div : i / 2 = k := by omega
  rw [hk_div] at hSing
  have hRefl : ∀ j : ℤ, ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
      Finset (DihedralGroup 0)) ∈ A.basicSets := by
    intro j
    have hmul := A.mul_right_mem_basicSets_of_singleton hSing (hSym (j - k))
    have hEq : ({rotGen ^ (j - k), rotGen ^ (-(j - k))} : Finset (DihedralGroup 0)).map
          (Equiv.mulRight (rotGen ^ k * reflGen)).toEmbedding =
        {rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} := by
      ext g
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton]
      have h1 : (Equiv.mulRight (rotGen ^ k * reflGen)) (rotGen ^ (j - k)) =
          rotGen ^ j * reflGen := by
        change rotGen ^ (j - k) * (rotGen ^ k * reflGen) = rotGen ^ j * reflGen
        rw [rotGen_zpow_mul_refl_mul, sub_add_cancel]
      have h2 : (Equiv.mulRight (rotGen ^ k * reflGen)) (rotGen ^ (-(j - k))) =
          rotGen ^ (i - j) * reflGen := by
        change rotGen ^ (-(j - k)) * (rotGen ^ k * reflGen) = rotGen ^ (i - j) * reflGen
        rw [rotGen_zpow_mul_refl_mul, show -(j - k) + k = i - j by omega]
      exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩; exacts [Or.inl h1, Or.inr h2],
        by rintro (rfl | rfl); exacts [⟨rotGen ^ (j - k), Or.inl rfl, h1⟩,
          ⟨rotGen ^ (-(j - k)), Or.inr rfl, h2⟩]⟩
    exact hEq ▸ hmul
  exact eq_flipOrbitSchurRing_of_mem_reflPairs A hSym hRefl

private lemma odd_inter_refl_eq {i j : ℤ} (hm : ¬ Even i) (hj : j ≠ 0) :
    (({rotGen ^ j, rotGen ^ (-j)} : Finset (DihedralGroup 0)) *
        {reflGen, rotGen ^ i * reflGen}) ∩
      (({reflGen, rotGen ^ i * reflGen} : Finset (DihedralGroup 0)) *
        {rotGen ^ (i + j), rotGen ^ (-(i + j))}) =
      {rotGen ^ (i + j) * reflGen, rotGen ^ (-j) * reflGen} := by
  obtain ⟨_, _⟩ := Int.not_even_iff_odd.mp hm
  ext g
  simp only [Finset.mem_inter, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, ⟨u, hu, v, hv, hEq⟩⟩
    have hL : x * y = rotGen ^ j * reflGen ∨ x * y = rotGen ^ (i + j) * reflGen ∨
        x * y = rotGen ^ (-j) * reflGen ∨ x * y = rotGen ^ (i - j) * reflGen := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by rw [rotGen_zpow_mul_refl_mul, add_comm]))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (by rw [rotGen_zpow_mul_refl_mul, sub_eq_neg_add])))
    have hR : u * v = rotGen ^ (-(i + j)) * reflGen ∨ u * v = rotGen ^ (i + j) * reflGen ∨
        u * v = rotGen ^ (-j) * reflGen ∨ u * v = rotGen ^ (2 * i + j) * reflGen := by
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl (by rw [reflGen_mul_rotGen_zpow])
      · exact Or.inr (Or.inl (by rw [reflGen_mul_rotGen_zpow, neg_neg]))
      · exact Or.inr (Or.inr (Or.inl (by rw [refl_mul_rotGen_zpow, sub_add_cancel_left])))
      · exact Or.inr (Or.inr (Or.inr (by rw [refl_mul_rotGen_zpow]; congr 2; ring)))
    rw [hEq] at hR
    rcases hL with h1 | h1 | h1 | h1
    · exfalso; rcases hR with h2 | h2 | h2 | h2 <;>
        have hidx := refl_inj.mp (h1.symm.trans h2) <;> omega
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso; rcases hR with h2 | h2 | h2 | h2 <;>
        have hidx := refl_inj.mp (h1.symm.trans h2) <;> omega
  · rintro (rfl | rfl)
    · refine ⟨⟨rotGen ^ j, Or.inl rfl, rotGen ^ i * reflGen, Or.inr rfl, ?_⟩,
        ⟨reflGen, Or.inl rfl, rotGen ^ (-(i + j)), Or.inr rfl, ?_⟩⟩
      · rw [rotGen_zpow_mul_refl_mul, add_comm]
      · rw [reflGen_mul_rotGen_zpow, neg_neg]
    · refine ⟨⟨rotGen ^ (-j), Or.inr rfl, reflGen, Or.inl rfl, rfl⟩,
        ⟨rotGen ^ i * reflGen, Or.inr rfl, rotGen ^ (i + j), Or.inl rfl, ?_⟩⟩
      rw [refl_mul_rotGen_zpow, sub_add_cancel_left]

private lemma eq_flipOrbitSchurRing_of_odd {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0))
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    {i : ℤ} (hi : i ≠ 0) (hD : A.basicSet reflGen = {reflGen, rotGen ^ i * reflGen})
    (hOdd : ¬ Even i) :
    A = flipOrbitSchurRing F i := by
  have hpair_ne : ∀ j : ℤ, j ≠ 0 →
      ({rotGen ^ (i + j) * reflGen, rotGen ^ (-j) * reflGen} :
        Finset (DihedralGroup 0)) ∈ A.basicSets := by
    intro j hj
    let D := A.basicSet reflGen
    have hDmem : D ∈ A.basicSets := A.basicSet_mem reflGen
    let S₁ : Finset (DihedralGroup 0) := {rotGen ^ j, rotGen ^ (-j)} * D
    let S₂ : Finset (DihedralGroup 0) := D * {rotGen ^ (i + j), rotGen ^ (-(i + j))}
    have hS₁₂ : A.IsASet ((S₁ ∩ S₂ : Finset (DihedralGroup 0)) : Set (DihedralGroup 0)) := by
      rw [Finset.coe_inter]
      exact A.isASet_inter
        (A.isASet_mul_finset (A.isASet_of_mem_basicSets (hSym j)) (A.isASet_of_mem_basicSets hDmem))
        (A.isASet_mul_finset (A.isASet_of_mem_basicSets hDmem)
          (A.isASet_of_mem_basicSets (hSym (i + j))))
    have hInter : S₁ ∩ S₂ = {rotGen ^ (i + j) * reflGen, rotGen ^ (-j) * reflGen} := by
      dsimp only [S₁, S₂, D]; rw [hD]; exact odd_inter_refl_eq hOdd hj
    rw [hInter] at hS₁₂
    let B := A.basicSet (rotGen ^ (-j) * reflGen)
    have hB : B ∈ A.basicSets := A.basicSet_mem _
    have hB_sub : B ⊆ {rotGen ^ (i + j) * reflGen, rotGen ^ (-j) * reflGen} :=
      Finset.coe_subset.mp (hS₁₂ (rotGen ^ (-j) * reflGen)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hmem_other : rotGen ^ (i + j) * reflGen ∈ B := by
      by_contra hnot
      have hB_sing : B = {rotGen ^ (-j) * reflGen} :=
        Finset.Subset.antisymm (fun x hx ↦ by
          rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hx'
          · exact absurd hx hnot
          · exact hx') (Finset.singleton_subset_iff.mpr (A.mem_basicSet_self _))
      exact hOdd ((exists_singleton_refl_iff_even A hSym hi hD).mp
        ⟨-j, neg_ne_zero.mpr hj, hB_sing ▸ hB⟩)
    have hB_eq : B = {rotGen ^ (i + j) * reflGen, rotGen ^ (-j) * reflGen} :=
      Finset.Subset.antisymm hB_sub (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem_other
        · rw [Finset.mem_singleton.mp hx']; exact A.mem_basicSet_self _)
    exact hB_eq ▸ hB
  have hRefl : ∀ j : ℤ, ({rotGen ^ j * reflGen, rotGen ^ (i - j) * reflGen} :
      Finset (DihedralGroup 0)) ∈ A.basicSets := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have hD' : ({rotGen ^ (0 : ℤ) * reflGen, rotGen ^ (i - 0) * reflGen} :
          Finset (DihedralGroup 0)) = A.basicSet reflGen := by
        rw [hD, zpow_zero, one_mul, sub_zero]
      exact hD' ▸ A.basicSet_mem reflGen
    · have hp := hpair_ne (-j) (neg_ne_zero.mpr hj)
      rw [neg_neg, ← sub_eq_add_neg, Finset.pair_comm] at hp
      exact hp
  exact eq_flipOrbitSchurRing_of_mem_reflPairs A hSym hRefl

private lemma eq_flipOrbitSchurRing_of_card_eq_two {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup)
    (hSym : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets)
    (hCard : (A.basicSet reflGen).card = 2) :
    ∃ i : ℤ, i ≠ 0 ∧ A = flipOrbitSchurRing F i := by
  let D := A.basicSet reflGen
  have hdiff_card : (D.erase reflGen).card = 1 := by
    have hdiff := Finset.card_erase_of_mem (A.mem_basicSet_self reflGen)
    change (D.erase reflGen).card = D.card - 1 at hdiff
    change D.card = 2 at hCard
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_card
  obtain ⟨hxne, hxD⟩ := Finset.mem_erase.mp (hx ▸ Finset.mem_singleton_self x)
  obtain ⟨i, rfl⟩ := basicSet_reflGen_subset_reflections A hZ x hxD
  have hi : i ≠ 0 := fun h0 ↦ hxne (by simp [h0])
  have hD : D = {reflGen, rotGen ^ i * reflGen} := by
    ext g
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hg : g = reflGen
    · subst hg; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ A.mem_basicSet_self reflGen⟩
    · have hmem_diff : g ∈ D.erase reflGen ↔ g ∈ ({rotGen ^ i * reflGen} :
          Finset (DihedralGroup 0)) := by rw [hx]
      rw [Finset.mem_erase, Finset.mem_singleton] at hmem_diff
      exact ⟨fun hgD ↦ Or.inr (hmem_diff.mp ⟨hg, hgD⟩),
        fun h ↦ h.elim (fun h0 ↦ absurd h0 hg) fun h1 ↦ (hmem_diff.mpr h1).2⟩
  refine ⟨i, hi, ?_⟩
  by_cases hEven : Even i
  · exact eq_flipOrbitSchurRing_of_even A hSym hi hD hEven
  · exact eq_flipOrbitSchurRing_of_odd A hSym hi hD hEven

end Cases

/-! ### 3. Theorem 1.2 and Rational Non-Vacuity Witnesses -/

section MainTheorem

/-- **Theorem 1.2** (`\label{1451b}`, exact Schur-ring equality form): any Schur ring
`A : Algebra.SchurRing F (DihedralGroup 0)` in characteristic zero admitting `rotSubgroup` as an
`A`-subgroup equals `discrete F (DihedralGroup 0)` or `flipOrbitSchurRing F i` for some `i : ℤ`,
and in the latter case is an orbit Schur ring. -/
theorem theorem_1_2_eq {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup) :
    A = discrete F (DihedralGroup 0) ∨ ∃ i : ℤ, A = flipOrbitSchurRing F i ∧ A.IsOrbit := by
  rcases restrict_rotSubgroup_cases A hZ with hDisc | hSym
  · exact Or.inl (eq_discrete_of_discrete_restrict A hZ hDisc)
  · right
    have hSym' : ∀ k : ℤ, ({rotGen ^ k, rotGen ^ (-k)} : Finset (DihedralGroup 0)) ∈ A.basicSets :=
      fun k ↦ hSym k ▸ A.basicSet_mem (rotGen ^ k)
    have hle := card_basicSet_reflGen_le_two A hZ hSym'
    have hpos : 0 < (A.basicSet reflGen).card := (A.basicSet_nonempty reflGen).card_pos
    have h12 : (A.basicSet reflGen).card = 1 ∨ (A.basicSet reflGen).card = 2 := by omega
    rcases h12 with h1 | h2
    · exact ⟨0, eq_flipOrbitSchurRing_zero_of_card_eq_one A hSym' h1,
        (eq_flipOrbitSchurRing_zero_of_card_eq_one A hSym' h1) ▸ isOrbit_flipOrbitSchurRing F 0⟩
    · obtain ⟨i, _, hEq⟩ := eq_flipOrbitSchurRing_of_card_eq_two A hZ hSym' h2
      exact ⟨i, hEq, hEq ▸ isOrbit_flipOrbitSchurRing F i⟩

/-- **Theorem 1.2** (`\label{1451b}`, automorphism-transport form with `i ≠ 0`): any Schur ring
`A : Algebra.SchurRing F (DihedralGroup 0)` in characteristic zero admitting `rotSubgroup` as an
`A`-subgroup equals `discrete F (DihedralGroup 0)` or is carried by a group automorphism
`ψ : MulAut (DihedralGroup 0)` onto the orbit Schur ring `flipOrbitSchurRing F i` for some
`i ≠ 0`. -/
theorem theorem_1_2 {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup) :
    A = discrete F (DihedralGroup 0) ∨
      ∃ i : ℤ, i ≠ 0 ∧
        (∃ ψ : MulAut (DihedralGroup 0), mapEquiv ψ A = flipOrbitSchurRing F i) ∧
        (flipOrbitSchurRing F i).IsOrbit := by
  rcases theorem_1_2_eq A hZ with rfl | ⟨i, rfl, _⟩
  · exact Or.inl rfl
  · right
    by_cases hi : i = 0
    · subst hi
      refine ⟨2, by decide, ⟨shiftAut 1, ?_⟩, isOrbit_flipOrbitSchurRing F 2⟩
      simpa using mapEquiv_shiftAut_flipOrbitSchurRing F 1 0
    · refine ⟨i, hi, ⟨shiftAut 0, ?_⟩, isOrbit_flipOrbitSchurRing F i⟩
      simpa using mapEquiv_shiftAut_flipOrbitSchurRing F 0 i

private noncomputable def algEquivOfFlipEq {F : Type*} [Field F]
    {A : Algebra.SchurRing F (DihedralGroup 0)}
    {m i j : ℤ} (hEq : A = flipOrbitSchurRing F i) (hadd : i + 2 * m = j) :
    A.toSubalgebra ≃ₐ[F] (flipOrbitSchurRing F j).toSubalgebra :=
  let hmap : (mapEquiv (shiftAut m) A).toSubalgebra = (flipOrbitSchurRing F j).toSubalgebra := by
    rw [hEq, mapEquiv_shiftAut_flipOrbitSchurRing, hadd]
  (algEquivMapEquiv (shiftAut m) A).trans (Subalgebra.equivOfEq _ _ hmap)

/-- **Theorem 1.2** (`\label{1451b}`, `AlgEquiv` form): any Schur ring
`A : Algebra.SchurRing F (DihedralGroup 0)` in characteristic zero admitting `rotSubgroup` as an
`A`-subgroup either equals `discrete F (DihedralGroup 0)` or is isomorphic as an `F`-algebra to
`(flipOrbitSchurRing F i).toSubalgebra` for some `i ≠ 0` and is an orbit Schur ring. -/
theorem theorem_1_2_algEquiv {F : Type*} [Field F] [CharZero F]
    (A : Algebra.SchurRing F (DihedralGroup 0)) (hZ : A.IsASubgroup rotSubgroup) :
    A = discrete F (DihedralGroup 0) ∨
      ∃ i : ℤ, i ≠ 0 ∧
        Nonempty (A.toSubalgebra ≃ₐ[F] (flipOrbitSchurRing F i).toSubalgebra) ∧
        A.IsOrbit := by
  rcases theorem_1_2_eq A hZ with rfl | ⟨j, hj_eq, hOrb⟩
  · exact Or.inl rfl
  · right
    rcases eq_or_ne j 0 with rfl | hj
    · exact ⟨2, by decide, ⟨algEquivOfFlipEq (m := 1) hj_eq rfl⟩, hOrb⟩
    · exact ⟨j, hj, ⟨algEquivOfFlipEq (m := 0) hj_eq (by ring)⟩, hOrb⟩

/-- Over `ℚ`, `flipOrbitSchurRing ℚ i` is strictly different from `discrete ℚ (DihedralGroup 0)`.
-/
theorem flipOrbitSchurRing_rat_ne_discrete (i : ℤ) :
    flipOrbitSchurRing ℚ i ≠ discrete ℚ (DihedralGroup 0) := by
  intro hEq
  have hbas : ({rotGen, rotGen⁻¹} : Finset (DihedralGroup 0)) ∈
      (discrete ℚ (DihedralGroup 0)).basicSets :=
    hEq ▸ (basicSets_flipOrbitSchurRing ℚ i).symm ▸ mem_flipPartition.mpr (Or.inr ⟨1, by simp⟩)
  obtain ⟨g, hg⟩ := (mem_discrete_basicSets ℚ _).mp hbas
  have h1 : rotGen = g := by
    simpa using Finset.ext_iff.mp hg rotGen |>.mp (Finset.mem_insert_self _ _)
  have h2 : rotGen⁻¹ = g := by
    simpa using Finset.ext_iff.mp hg rotGen⁻¹ |>.mp
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact rotGen_ne_inv (h1.trans h2.symm)

/-- Joint non-vacuity witness over `ℚ` for `i = 0` (`flipOrbitSchurRing ℚ 0`). -/
theorem nonvacuity_flip_zero : (flipOrbitSchurRing ℚ 0).IsASubgroup rotSubgroup :=
  isASubgroup_rotSubgroup_flipOrbitSchurRing ℚ 0

/-- Joint non-vacuity witness over `ℚ` for `i = 1` (`flipOrbitSchurRing ℚ 1`). -/
theorem nonvacuity_flip_one : (flipOrbitSchurRing ℚ 1).IsASubgroup rotSubgroup :=
  isASubgroup_rotSubgroup_flipOrbitSchurRing ℚ 1

end MainTheorem

end Papers.arxiv_2305_08608

end
