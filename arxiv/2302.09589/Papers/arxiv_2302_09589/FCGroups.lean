module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.LocallySubexponential
public import Papers.arxiv_2302_09589.Basic

import PaperLib.Algebra.MonoidAlgebra.ConnellArtinian

/-!
# Generalized Torsion Elements in FC-Groups

This module proves that in every FC-group (a group in which every conjugacy class is finite),
generalized torsion elements coincide with ordinary torsion elements
($\mathrm{T}_{\bullet}(G) = \mathrm{T}(G)$). It then analyzes finite conjugation-invariant subsets
consisting of generalized torsion elements: we prove the unconditional FC-group and finite-index
center conclusion for $\langle X \rangle$, construct a counterexample on the infinite dihedral group
$D_{\infty}$ (`DihedralGroup 0`) refuting the unlabelled Section 2 corollary when generalized
torsion is witnessed only in the ambient group, and prove the repaired finiteness theorems under
subgroup-level generalized torsion or an ambient FC-group hypothesis.

## Main declarations

* `isGeneralizedTorsion_isOfFinOrder_of_isFCGroup`,
  `isGeneralizedTorsion_iff_isOfFinOrder_of_isFCGroup`,
  `generalizedTorsion_eq_torsionSet_of_isFCGroup`: in an FC-group $G$, every generalized torsion
  element has finite order, so $\mathrm{T}_{\bullet}(G) = \mathrm{T}(G)$.
* `normal_and_isFCGroup_closure_of_finite_conjInvariant`: for any finite conjugation-invariant
  subset $X \subseteq G$, the subgroup $\langle X \rangle$ is normal in $G$, is an FC-group, and has
  a center of finite index.
* `rotUnitPairSet`, `finite_rotUnitPairSet`, `conj_mem_rotUnitPairSet`,
  `mul_conj_mem_rotUnitPairSet`, `rotUnitPairSet_subset_generalizedTorsion`,
  `infinite_closure_rotUnitPairSet`, `not_finite_closure_rotUnitPairSet`,
  `exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure`, and
  `not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure`: the $2$-element
  conjugation-invariant subset $\{r, r^{-1}\} \subseteq \mathrm{T}_{\bullet}(D_{\infty})$ whose
  generated normal subgroup in $D_{\infty}$ is infinite, refuting the unlabelled Section 2
  corollary.
* `normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure` and
  `normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup`: Dietzmann-type finiteness
  of $\langle X \rangle$ when each element of $X$ is generalized torsion in $\langle X \rangle$ or
  when the ambient group $G$ is an FC-group.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 1, , and its proof in Section 2:
  `isGeneralizedTorsion_isOfFinOrder_of_isFCGroup`,
  `isGeneralizedTorsion_iff_isOfFinOrder_of_isFCGroup`, and
  `generalizedTorsion_eq_torsionSet_of_isFCGroup`.
* Section 2, unlabelled corollary following the proof of :
  `normal_and_isFCGroup_closure_of_finite_conjInvariant`, `rotUnitPairSet`,
  `exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure`,
  `not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure`,
  `normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure`, and
  `normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup`.

## Formalization notes

* Section 2, unlabelled corollary following the proof of :
  the statement asserts that in an arbitrary group $G$, a finite normal subset
  $X \subseteq \mathrm{T}_{\bullet}(G)$ generates a finite normal subgroup $N = \langle X \rangle$.
  The first paragraph of the proof establishes unconditionally that $N$ is normal in $G$, $Z(N)$
  has finite index in $N$, and $N$ is an FC-group
  (`normal_and_isFCGroup_closure_of_finite_conjInvariant`). The concluding step applies
   to $N$ to deduce $X \subseteq \mathrm{T}(G)$, which requires generalized torsion
  witnesses inside $N$ rather than in the ambient group $G$. In the infinite dihedral group
  $D_{\infty}$ (`DihedralGroup 0`), the $2$-element normal subset $X = \{r, r^{-1}\}$ satisfies
  $X \subseteq \mathrm{T}_{\bullet}(D_{\infty})$ while generating an infinite normal subgroup
  (`exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure`,
  `not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure`). Finiteness of
  $\langle X \rangle$ holds when every $x \in X$ is generalized torsion in $\langle X \rangle$
  (`normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure`) or when $G$
  itself is an FC-group (`normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup`).
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

section FCGroupTorsion

/-- In an FC-group $G$, every generalized torsion element has finite order. -/
theorem isGeneralizedTorsion_isOfFinOrder_of_isFCGroup {G : Type*} [Group G] [Group.IsFCGroup G]
    {x : G} (hx : Group.IsGeneralizedTorsion x) : IsOfFinOrder x := by
  obtain ⟨k, hk, g, hprod⟩ := Group.isGeneralizedTorsion_iff.mp hx
  rw [Group.evalConjWord_def] at hprod
  let S : Set G := insert x (Set.range g)
  have hSfin : S.Finite := (Set.finite_range g).insert x
  let H : Subgroup G := Subgroup.closure S
  have hHFG : Group.FG H :=
    (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff H).mpr ⟨S, rfl, hSfin⟩)
  have hHFC : Group.IsFCGroup H := Group.IsFCGroup.subgroup H
  let xH : H := ⟨x, Subgroup.subset_closure (Set.mem_insert x _)⟩
  have hxH : Group.IsGeneralizedTorsion xH := by
    refine Group.isGeneralizedTorsion_iff.mpr ⟨k, hk,
      fun i ↦ ⟨g i, Subgroup.subset_closure (Set.mem_insert_of_mem x ⟨i, rfl⟩)⟩, ?_⟩
    rw [Group.evalConjWord_def]
    apply Subtype.ext
    have hmap : ((List.ofFn fun i : Fin k ↦
        (⟨g i, Subgroup.subset_closure (Set.mem_insert_of_mem x ⟨i, rfl⟩)⟩ : H)⁻¹ * xH *
          ⟨g i, Subgroup.subset_closure (Set.mem_insert_of_mem x ⟨i, rfl⟩)⟩).prod : G) =
        (List.ofFn fun i : Fin k ↦ (g i)⁻¹ * x * g i).prod := by
      rw [Subgroup.val_list_prod, List.map_ofFn]
      rfl
    exact hmap.trans hprod
  have hZfin : (Subgroup.center H).FiniteIndex := Group.IsFCGroup.hasFiniteIndex_center_of_fg
  set n : ℕ := (Subgroup.center H).index
  have hn : 0 < n := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let θ : H →* H := (Subgroup.center ↥H).subtype.comp (MonoidHom.transferCenterPow ↥H)
  have hθx : θ xH = xH ^ n := MonoidHom.transferCenterPow_apply xH
  have hθmem : θ xH ∈ Subgroup.center ↥H := (MonoidHom.transferCenterPow ↥H xH).2
  have hfin_powH : IsOfFinOrder (xH ^ n) :=
    generalizedTorsion_inter_center_subset_torsionSet
      ⟨Group.mem_generalizedTorsion_iff.mpr (hθx ▸ hxH.map θ), hθmem⟩
  have hfin_pow : IsOfFinOrder (x ^ n) := by
    have hcoe : ((xH ^ n : H) : G) = x ^ n := Subgroup.coe_pow H xH n
    exact hcoe ▸ Submonoid.isOfFinOrder_coe.mpr hfin_powH
  exact (isOfFinOrder_pow.mp hfin_pow).resolve_right hn.ne'

/-- In an FC-group $G$, an element is generalized torsion if and only if it has finite order. -/
theorem isGeneralizedTorsion_iff_isOfFinOrder_of_isFCGroup {G : Type*} [Group G]
    [Group.IsFCGroup G] {x : G} : Group.IsGeneralizedTorsion x ↔ IsOfFinOrder x :=
  ⟨isGeneralizedTorsion_isOfFinOrder_of_isFCGroup, Group.IsGeneralizedTorsion.of_isOfFinOrder⟩

/-- In an FC-group $G$, the generalized torsion subset $\mathrm{T}_{\bullet}(G)$ coincides with the
torsion subset $\mathrm{T}(G)$. -/
theorem generalizedTorsion_eq_torsionSet_of_isFCGroup (G : Type*) [Group G] [Group.IsFCGroup G] :
    Group.generalizedTorsion G = torsionSet G := by
  ext x
  rw [Group.mem_generalizedTorsion_iff, mem_torsionSet_iff,
    isGeneralizedTorsion_iff_isOfFinOrder_of_isFCGroup]

end FCGroupTorsion

section ConjInvariantClosure

/-- If $X$ is a finite conjugation-invariant subset of a group $G$, then the subgroup
$\langle X \rangle$ generated by $X$ is normal in $G$, is an FC-group, and has a center of finite
index. -/
theorem normal_and_isFCGroup_closure_of_finite_conjInvariant {G : Type*} [Group G] {X : Set G}
    (hfin : X.Finite) (hconj : ∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X) :
    (Subgroup.closure X).Normal ∧ Group.IsFCGroup ↥(Subgroup.closure X) ∧
      (Subgroup.center ↥(Subgroup.closure X)).FiniteIndex := by
  have hconj' : ∀ g : G, ∀ x ∈ X, g * x * g⁻¹ ∈ X := fun g x hx ↦ by
    simpa using hconj g⁻¹ x hx
  have hnorm : (Subgroup.closure X).Normal := Group.normal_closure_of_conj_mem hconj'
  let N : Subgroup G := Subgroup.closure X
  let aN : X → N := fun a ↦ ⟨a.1, Subgroup.subset_closure a.2⟩
  have hcent_fin : ∀ a : X, (Subgroup.centralizer {aN a}).FiniteIndex := fun a ↦ by
    have hcarr_fin : (conjugatesOf (aN a)).Finite := by
      refine (hfin.subset fun z hz ↦ ?_).of_finite_image N.subtype_injective.injOn
      obtain ⟨y, hy, rfl⟩ := hz
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      exact hconj' c.1 a.1 a.2
    rw [Subgroup.finiteIndex_iff, Subgroup.index_centralizer_eq_ncard]
    exact ((Set.ncard_pos hcarr_fin).mpr ⟨aN a, mem_conjugatesOf_self⟩).ne'
  have hcenter_eq : Subgroup.center N = ⨅ a : X, Subgroup.centralizer {aN a} := by
    refine le_antisymm (le_iInf fun a z hz ↦ ?_) fun z hz ↦ ?_
    · rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Subgroup.mem_center_iff.mp hz (aN a)
    · have hsub : N ≤ Subgroup.centralizer {(z : G)} := by
        rw [Subgroup.closure_le]
        intro x hx y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have hza := Subgroup.mem_iInf.mp hz ⟨x, hx⟩
        rw [Subgroup.mem_centralizer_iff] at hza
        exact (congrArg Subtype.val (hza (aN ⟨x, hx⟩) rfl)).symm
      rw [Subgroup.mem_center_iff]
      intro y
      have hyz := hsub y.2
      rw [Subgroup.mem_centralizer_iff] at hyz
      exact Subtype.ext (hyz (z : G) rfl).symm
  have hXfin : Finite X := hfin.to_subtype
  have hZfin : (Subgroup.center N).FiniteIndex := by
    rw [hcenter_eq]
    exact Subgroup.finiteIndex_iInf hcent_fin
  have hNFC : Group.IsFCGroup N := by
    refine Group.isFCGroup_iff_finite_index_centralizer.mpr fun y ↦ ?_
    have hle : Subgroup.center N ≤ Subgroup.centralizer {y} := by
      rintro z hz u rfl
      exact Subgroup.mem_center_iff.mp hz u
    exact Subgroup.finiteIndex_of_le hle
  exact ⟨hnorm, hNFC, hZfin⟩

end ConjInvariantClosure

section DihedralCounterexample

/-- The $2$-element subset $\{r, r^{-1}\}$ of the infinite dihedral group `DihedralGroup 0`. -/
@[expose]
def rotUnitPairSet : Set (DihedralGroup 0) := {DihedralGroup.r 1, DihedralGroup.r (-1)}

/-- Definitional formula for `rotUnitPairSet`. -/
theorem rotUnitPairSet_def :
    rotUnitPairSet = {DihedralGroup.r 1, DihedralGroup.r (-1)} := rfl

/-- Membership characterization for `rotUnitPairSet`. -/
@[simp, grind =]
theorem mem_rotUnitPairSet_iff {x : DihedralGroup 0} :
    x ∈ rotUnitPairSet ↔ x = DihedralGroup.r 1 ∨ x = DihedralGroup.r (-1) :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- The subset `rotUnitPairSet` is finite. -/
theorem finite_rotUnitPairSet : rotUnitPairSet.Finite :=
  (Set.finite_singleton (DihedralGroup.r (-1))).insert (DihedralGroup.r 1)

/-- `rotUnitPairSet` is closed under conjugation $x \mapsto g^{-1} x g$ in `DihedralGroup 0`. -/
theorem conj_mem_rotUnitPairSet (g : DihedralGroup 0) {x : DihedralGroup 0}
    (hx : x ∈ rotUnitPairSet) : g⁻¹ * x * g ∈ rotUnitPairSet := by
  rcases mem_rotUnitPairSet_iff.mp hx with rfl | rfl <;> rcases g with i | i
  · rw [mem_rotUnitPairSet_iff]; left
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]; congr 1; ring
  · rw [mem_rotUnitPairSet_iff]; right
    simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1; ring
  · rw [mem_rotUnitPairSet_iff]; right
    simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]; congr 1; ring
  · rw [mem_rotUnitPairSet_iff]; left
    simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1; ring

/-- `rotUnitPairSet` is closed under conjugation $x \mapsto g x g^{-1}$ in `DihedralGroup 0`. -/
theorem mul_conj_mem_rotUnitPairSet (g : DihedralGroup 0) {x : DihedralGroup 0}
    (hx : x ∈ rotUnitPairSet) : g * x * g⁻¹ ∈ rotUnitPairSet := by
  simpa using conj_mem_rotUnitPairSet g⁻¹ hx

/-- Every element of `rotUnitPairSet` is a generalized torsion element of `DihedralGroup 0`. -/
theorem rotUnitPairSet_subset_generalizedTorsion :
    rotUnitPairSet ⊆ Group.generalizedTorsion (DihedralGroup 0) := by
  rw [generalizedTorsion_dihedralGroup_zero]
  exact Set.subset_univ _

/-- The subgroup of `DihedralGroup 0` generated by `rotUnitPairSet` is infinite. -/
theorem infinite_closure_rotUnitPairSet : Infinite ↥(Subgroup.closure rotUnitPairSet) := by
  let rSub : Subgroup.closure rotUnitPairSet :=
    ⟨DihedralGroup.r 1, Subgroup.subset_closure (mem_rotUnitPairSet_iff.mpr (Or.inl rfl))⟩
  refine Infinite.of_injective (fun k : ℕ ↦ rSub ^ k) fun m n hmn ↦ ?_
  have hval : (DihedralGroup.r 1 : DihedralGroup 0) ^ m =
    (DihedralGroup.r 1 : DihedralGroup 0) ^ n := by
    simpa [rSub] using congrArg Subtype.val hmn
  rw [DihedralGroup.r_one_pow, DihedralGroup.r_one_pow] at hval
  injection hval with hcast
  exact Nat.cast_injective hcast

/-- The subgroup of `DihedralGroup 0` generated by `rotUnitPairSet` is not finite. -/
theorem not_finite_closure_rotUnitPairSet : ¬ Finite ↥(Subgroup.closure rotUnitPairSet) :=
  not_finite_iff_infinite.mpr infinite_closure_rotUnitPairSet

/-- There exists a finite nonempty conjugation-invariant subset $X$ of `DihedralGroup 0` contained
in $\mathrm{T}_{\bullet}(\mathrm{DihedralGroup}\ 0)$ whose generated normal subgroup
$\langle X \rangle$ is infinite. -/
theorem exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure :
    ∃ X : Set (DihedralGroup 0),
      X.Finite ∧ X.Nonempty ∧ (∀ g : DihedralGroup 0, ∀ x ∈ X, g⁻¹ * x * g ∈ X) ∧
        X ⊆ Group.generalizedTorsion (DihedralGroup 0) ∧ (Subgroup.closure X).Normal ∧
        Infinite ↥(Subgroup.closure X) :=
  ⟨rotUnitPairSet, finite_rotUnitPairSet,
    ⟨DihedralGroup.r 1, mem_rotUnitPairSet_iff.mpr (Or.inl rfl)⟩,
    fun g _ hx ↦ conj_mem_rotUnitPairSet g hx, rotUnitPairSet_subset_generalizedTorsion,
    (normal_and_isFCGroup_closure_of_finite_conjInvariant finite_rotUnitPairSet
      fun g _ hx ↦ conj_mem_rotUnitPairSet g hx).1,
    infinite_closure_rotUnitPairSet⟩

/-- Refutation of the unlabelled Section 2 corollary of `arXiv:2302.09589v1`: it is false that for
every group $G$ and every finite conjugation-invariant subset
$X \subseteq \mathrm{T}_{\bullet}(G)$, the generated subgroup $\langle X \rangle$ is finite. -/
theorem not_forall_finite_conjInvariant_subset_generalizedTorsion_finite_closure :
    ¬ ∀ (G : Type) [Group G] (X : Set G),
      X.Finite → (∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X) →
        X ⊆ Group.generalizedTorsion G → Finite ↥(Subgroup.closure X) := by
  intro h
  obtain ⟨X, hfin, -, hconj, hsub, -, hinf⟩ :=
    exists_finite_conjInvariant_subset_generalizedTorsion_infinite_closure
  exact not_finite_iff_infinite.mpr hinf (h (DihedralGroup 0) X hfin hconj hsub)

end DihedralCounterexample

section RepairedConjInvariantClosure

/-- If $X$ is a finite conjugation-invariant subset of a group $G$ and every element of $X$ is a
generalized torsion element inside the subgroup $\langle X \rangle$, then $\langle X \rangle$ is a
finite normal subgroup of $G$. -/
theorem normal_and_finite_closure_of_finite_conjInvariant_of_isGeneralizedTorsion_closure
    {G : Type*} [Group G] {X : Set G} (hfin : X.Finite)
    (hconj : ∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X)
    (htors : ∀ (x : G) (hx : x ∈ X),
      Group.IsGeneralizedTorsion (⟨x, Subgroup.subset_closure hx⟩ : Subgroup.closure X)) :
    (Subgroup.closure X).Normal ∧ Finite ↥(Subgroup.closure X) := by
  obtain ⟨hnorm, hFC, -⟩ := normal_and_isFCGroup_closure_of_finite_conjInvariant hfin hconj
  refine ⟨hnorm, Group.finite_closure_of_finite_of_conj_mem_of_isOfFinOrder hfin
    (fun g x hx ↦ by simpa using hconj g⁻¹ x hx) fun x hx ↦ ?_⟩
  exact Submonoid.isOfFinOrder_coe.mpr
    (isGeneralizedTorsion_isOfFinOrder_of_isFCGroup (htors x hx))

/-- In an FC-group $G$, every finite conjugation-invariant subset
$X \subseteq \mathrm{T}_{\bullet}(G)$ generates a finite normal subgroup of $G$. -/
theorem normal_and_finite_closure_of_finite_conjInvariant_of_isFCGroup
    {G : Type*} [Group G] [Group.IsFCGroup G] {X : Set G} (hfin : X.Finite)
    (hconj : ∀ g : G, ∀ x ∈ X, g⁻¹ * x * g ∈ X) (hX : X ⊆ Group.generalizedTorsion G) :
    (Subgroup.closure X).Normal ∧ Finite ↥(Subgroup.closure X) := by
  refine ⟨Group.normal_closure_of_conj_mem fun g x hx ↦ by simpa using hconj g⁻¹ x hx,
    Group.finite_closure_of_finite_of_conj_mem_of_isOfFinOrder hfin
      (fun g x hx ↦ by simpa using hconj g⁻¹ x hx) fun x hx ↦ ?_⟩
  exact isGeneralizedTorsion_isOfFinOrder_of_isFCGroup
    (Group.mem_generalizedTorsion_iff.mp (hX hx))

end RepairedConjInvariantClosure

end Papers.arxiv_2302_09589
