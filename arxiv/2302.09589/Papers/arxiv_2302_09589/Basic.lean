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

public import PaperLib.GroupTheory.Torsion.GeneralizedTorsion.Exponent
public import PaperLib.GroupTheory.Torsion.RealElement
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2302_09589.Defs

/-!
# Basic Properties, Dihedral and Symmetric Examples, and Product-One Tuple Counts

This module recalls and proves the introductory and Section 2–3 foundational results on generalized
torsion elements, generalized order, and generalized exponent in Raimundo Bastos, Csaba Schneider,
and Danilo Silveira, *"Generalized torsion elements in groups"* (`arXiv:2302.09589v1`), built on
the canonical `PaperLib.GroupTheory.GeneralizedTorsion` API under standard Lean axioms.

## Main declarations

* `generalizedOrder_le_orderOf`: for any torsion element $x \in G$, $o_{\bullet}(x) \le o(x)$.
* `isGeneralizedTorsion_of_subgroup`, `image_generalizedTorsion_subgroup_subset`,
  `isGeneralizedTorsion_map`, `image_generalizedTorsion_hom_subset`,
  `image_generalizedTorsion_mulAut`, `generalizedTorsion_inter_center_subset_torsionSet`,
  `generalizedOrder_eq_orderOf_of_mem_center`, `generalizedOrder_eq_orderOf_of_commGroup`, and
  `generalizedTorsion_eq_torsionSet_of_commGroup`: permanence under subgroups, homomorphisms,
  automorphisms, and agreement with classical torsion in the center and abelian groups.
* `isRealElem_iff_isGeneralizedTorsion_and_generalizedOrder_le_two` and
  `isRealElem_iff_generalizedOrder_eq_two`: characterization of real elements via
  $o_{\bullet}(x) \le 2$ (and $o_{\bullet}(x) = 2$ for $x \ne 1$).
* `isRealElem_perm_of_finite`, `hasGenExponent_perm_two`, `genExponent_perm_fin`,
  `orderOf_finRotate`, `generalizedOrder_finRotate`, and `exists_generalizedOrder_two_orderOf_eq`:
  symmetric groups $S_n$ ($n \ge 2$) have generalized exponent $2$, while $n$-cycles have
  generalized order $2$ and ordinary order $n$.
* `even_natCard_of_exists_generalizedOrder_eq_two` and
  `exists_injective_monoidHom_finite_hasGenExponent_two`: finite groups with an element of
  generalized order $2$ have even cardinality, and every finite group embeds into a finite group
  of generalized exponent $2$.
* `torsionSet_dihedralGroup_zero`, `generalizedTorsion_dihedralGroup_zero`,
  `hasGenExponent_dihedralGroup_zero`, and `genExponent_dihedralGroup_zero`: separation
  $\mathrm{T}(D_{\infty}) \subsetneq \mathrm{T}_{\bullet}(D_{\infty}) = D_{\infty}$ with
  $\exp_{\bullet}(D_{\infty}) = 2$ on the infinite dihedral group $D_{\infty}$.
* `isLeast_prodOneTupleCount_pos_generalizedOrder` and
  `generalizedOrder_eq_sInf_prodOneTupleCount`: characterization of $o_{\bullet}(g)$ as the
  minimal $k \ge 1$ with $\alpha_{C, k} > 0$ in a finite group $G$.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 1: inequality $o_{\bullet}(x) \le o(x)$ and infinite dihedral
  example $D_{\infty}$ (`DihedralGroup 0`).
* Section 2: abelian comparison, symmetric group $S_n$ and $n$-cycle example,
  finite-group proposition (even order when $o_{\bullet}(x) = 2$, and embedding into a finite
  group of generalized exponent $2$), real-element equivalence, and .
* Section 3: formula $o_{\bullet}(g) = \min\{k \ge 1 \mid \alpha_{C, k} > 0\}$.
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

universe u

section BasicPermanence

/-- For a torsion element $x \in G$, its generalized order is at most its ordinary order. -/
theorem generalizedOrder_le_orderOf {G : Type*} [Group G] {x : G} (hx : IsOfFinOrder x) :
    Group.generalizedOrder x ≤ orderOf x :=
  Group.generalizedOrder_le_orderOf hx

/-- Generalized torsion elements in a subgroup remain generalized torsion in the ambient group. -/
theorem isGeneralizedTorsion_of_subgroup {G : Type*} [Group G] {H : Subgroup G} {x : H}
    (hx : Group.IsGeneralizedTorsion x) : Group.IsGeneralizedTorsion (x : G) :=
  hx.map H.subtype

/-- The generalized torsion set of a subgroup $H \le G$ embeds into that of $G$. -/
theorem image_generalizedTorsion_subgroup_subset {G : Type*} [Group G] (H : Subgroup G) :
    (H.subtype '' Group.generalizedTorsion H) ⊆ Group.generalizedTorsion G := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Group.mem_generalizedTorsion_iff] at hx ⊢
  exact isGeneralizedTorsion_of_subgroup hx

/-- Group homomorphisms preserve generalized torsion elements. -/
theorem isGeneralizedTorsion_map {G K : Type*} [Group G] [Group K] (φ : G →* K) {x : G}
    (hx : Group.IsGeneralizedTorsion x) : Group.IsGeneralizedTorsion (φ x) :=
  hx.map φ

/-- Group homomorphisms carry $\mathrm{T}_{\bullet}(G)$ into $\mathrm{T}_{\bullet}(K)$. -/
theorem image_generalizedTorsion_hom_subset {G K : Type*} [Group G] [Group K] (φ : G →* K) :
    (φ '' Group.generalizedTorsion G) ⊆ Group.generalizedTorsion K := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Group.mem_generalizedTorsion_iff] at hx ⊢
  exact isGeneralizedTorsion_map φ hx

/-- Automorphisms of $G$ preserve $\mathrm{T}_{\bullet}(G)$ setwise. -/
theorem image_generalizedTorsion_mulAut {G : Type*} [Group G] (φ : MulAut G) :
    φ '' Group.generalizedTorsion G = Group.generalizedTorsion G := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Group.mem_generalizedTorsion_iff] at hx ⊢
    exact (Group.isGeneralizedTorsion_mulEquiv_iff φ).mpr hx
  · rw [Group.mem_generalizedTorsion_iff] at hy
    exact ⟨φ.symm y,
      Group.mem_generalizedTorsion_iff.mpr
        ((Group.isGeneralizedTorsion_mulEquiv_iff φ.symm).mpr hy),
      φ.apply_symm_apply y⟩

/-- Generalized torsion elements lying in the center are torsion elements. -/
theorem generalizedTorsion_inter_center_subset_torsionSet {G : Type*} [Group G] :
    Group.generalizedTorsion G ∩ (Subgroup.center G : Set G) ⊆ torsionSet G := by
  rintro x ⟨hx, hz⟩
  obtain ⟨k, hk, c, hc⟩ :=
    Group.isGeneralizedTorsion_iff.mp (Group.mem_generalizedTorsion_iff.mp hx)
  rw [Group.evalConjWord_of_mem_center c hz] at hc
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hc⟩

/-- For central elements of $G$, generalized order equals ordinary order. -/
theorem generalizedOrder_eq_orderOf_of_mem_center {G : Type*} [Group G] {x : G}
    (hz : x ∈ Subgroup.center G) : Group.generalizedOrder x = orderOf x := by
  by_cases hx : Group.IsGeneralizedTorsion x
  · have hfin : IsOfFinOrder x :=
      generalizedTorsion_inter_center_subset_torsionSet
        ⟨Group.mem_generalizedTorsion_iff.mpr hx, hz⟩
    refine le_antisymm (Group.generalizedOrder_le_orderOf hfin) ?_
    obtain ⟨c, hc⟩ := Group.exists_evalConjWord_eq_one_generalizedOrder hx
    rw [Group.evalConjWord_of_mem_center c hz] at hc
    exact orderOf_le_of_pow_eq_one (Group.generalizedOrder_pos_iff.mpr hx) hc
  · have hnfin : ¬ IsOfFinOrder x := fun h ↦ hx (Group.IsGeneralizedTorsion.of_isOfFinOrder h)
    rw [Group.generalizedOrder_eq_zero_iff.mpr hx, orderOf_eq_zero hnfin]

/-- In a commutative group, generalized order equals ordinary order. -/
theorem generalizedOrder_eq_orderOf_of_commGroup {G : Type*} [CommGroup G] (g : G) :
    Group.generalizedOrder g = orderOf g :=
  generalizedOrder_eq_orderOf_of_mem_center (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)

/-- In a commutative group, the generalized torsion set equals the torsion set. -/
theorem generalizedTorsion_eq_torsionSet_of_commGroup (G : Type*) [CommGroup G] :
    Group.generalizedTorsion G = torsionSet G := by
  ext x
  rw [Group.mem_generalizedTorsion_iff, mem_torsionSet_iff,
    CommGroup.isGeneralizedTorsion_iff_isOfFinOrder]

end BasicPermanence

section RealAndSymmetric

/-- An element $x \in G$ is real iff $x$ is generalized torsion with generalized order at most
$2$. -/
theorem isRealElem_iff_isGeneralizedTorsion_and_generalizedOrder_le_two {G : Type*} [Group G]
    {x : G} :
    Group.IsRealElem x ↔ Group.IsGeneralizedTorsion x ∧ Group.generalizedOrder x ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hle⟩ ↦ ?_⟩
  · by_cases hx1 : x = 1
    · subst hx1
      exact ⟨Group.IsGeneralizedTorsion.one, by simp⟩
    · obtain ⟨c, hc⟩ := Group.isRealElem_iff.mp h
      have h2 : Group.generalizedOrder x = 2 :=
        Group.generalizedOrder_eq_two_iff.mpr ⟨hx1, c⁻¹, by simpa using hc⟩
      exact ⟨Group.generalizedOrder_pos_iff.mp (by omega), by omega⟩
  · have hpos : 0 < Group.generalizedOrder x := Group.generalizedOrder_pos_iff.mpr hx
    rcases (by omega : Group.generalizedOrder x = 1 ∨ Group.generalizedOrder x = 2) with h1 | h2
    · rw [Group.generalizedOrder_eq_one_iff.mp h1]
      exact Group.isRealElem_one
    · obtain ⟨_, c, hc⟩ := Group.generalizedOrder_eq_two_iff.mp h2
      exact Group.isRealElem_iff.mpr ⟨c⁻¹, by simpa using hc⟩

/-- A nontrivial element $x \in G$ is real iff $o_{\bullet}(x) = 2$. -/
theorem isRealElem_iff_generalizedOrder_eq_two {G : Type*} [Group G] {x : G} (hx : x ≠ 1) :
    Group.IsRealElem x ↔ Group.generalizedOrder x = 2 := by
  rw [Group.generalizedOrder_eq_two_iff, Group.isRealElem_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨hx, c⁻¹, by simpa using hc⟩, fun ⟨_, c, hc⟩ ↦ ⟨c⁻¹, by simpa using hc⟩⟩

/-- Every permutation of a finite set is a real element of the symmetric group. -/
theorem isRealElem_perm_of_finite {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    Group.IsRealElem σ := by
  classical
  cases nonempty_fintype α
  exact Group.isRealElem_iff_isConj.mpr
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm)

/-- The symmetric group on any finite type with at least two elements has generalized exponent
$2$. -/
theorem hasGenExponent_perm_two {α : Type*} [Finite α] [Nontrivial α] :
    Group.HasGenExponent (Equiv.Perm α) 2 := by
  classical
  have hall : ∀ σ : Equiv.Perm α,
      Group.IsGeneralizedTorsion σ ∧ Group.generalizedOrder σ ≤ 2 := fun σ ↦
    isRealElem_iff_isGeneralizedTorsion_and_generalizedOrder_le_two.mp
      (isRealElem_perm_of_finite σ)
  refine ⟨Set.eq_univ_of_forall fun σ ↦ Group.mem_generalizedTorsion_iff.mpr (hall σ).1,
    ⟨Nat.zero_lt_two, fun σ ↦ (hall σ).2⟩, fun m hm ↦ ?_⟩
  by_contra! hm2
  have hm1 : m = 1 := by have := hm.1; omega
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hne : Equiv.swap a b ≠ 1 := fun h ↦
    hab (by simpa using congrArg (fun f : Equiv.Perm α ↦ f a) h.symm)
  have h1 : Group.generalizedOrder (Equiv.swap a b) = 1 := by
    have hle := hm1 ▸ hm.2 (Equiv.swap a b)
    have hpos := Group.generalizedOrder_pos_iff.mpr (hall (Equiv.swap a b)).1
    omega
  exact hne (Group.generalizedOrder_eq_one_iff.mp h1)

/-- For $n \ge 2$, the symmetric group on `Fin n` has generalized exponent $2$. -/
theorem genExponent_perm_fin {n : ℕ} (hn : 2 ≤ n) :
    Group.genExponent (Equiv.Perm (Fin n)) = 2 := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (hasGenExponent_perm_two (α := Fin n)).genExponent_eq

/-- For $n \ge 2$, the $n$-cycle `finRotate n` has ordinary order $n$. -/
theorem orderOf_finRotate {n : ℕ} (hn : 2 ≤ n) : orderOf (finRotate n) = n := by
  rw [← Equiv.Perm.lcm_cycleType, _root_.cycleType_finRotate_of_le hn,
    Multiset.lcm_singleton, normalize_eq]

/-- For $n \ge 2$, the $n$-cycle `finRotate n` has generalized order $2$. -/
theorem generalizedOrder_finRotate {n : ℕ} (hn : 2 ≤ n) :
    Group.generalizedOrder (finRotate n) = 2 := by
  have hord := orderOf_finRotate hn
  have hne : finRotate n ≠ 1 := fun h ↦ by
    rw [h, orderOf_one] at hord
    omega
  exact (isRealElem_iff_generalizedOrder_eq_two hne).mp (isRealElem_perm_of_finite (finRotate n))

/-- For every $n \ge 2$, there exists a finite group $G$ and an element $x \in G$ with generalized
order $2$ and ordinary order $n$. -/
theorem exists_generalizedOrder_two_orderOf_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : G),
      Group.generalizedOrder x = 2 ∧ orderOf x = n :=
  ⟨Equiv.Perm (Fin n), inferInstance, inferInstance, finRotate n,
    generalizedOrder_finRotate hn, orderOf_finRotate hn⟩

/-- A finite group containing an element of generalized order $2$ has even cardinality. -/
theorem even_natCard_of_exists_generalizedOrder_eq_two {G : Type*} [Group G] [Finite G]
    (h : ∃ x : G, Group.generalizedOrder x = 2) : Even (Nat.card G) := by
  obtain ⟨x, hx⟩ := h
  have hx1 : x ≠ 1 := fun h1 ↦ by simp [h1] at hx
  have hreal : Group.IsRealElem x := (isRealElem_iff_generalizedOrder_eq_two hx1).mpr hx
  by_contra heven
  exact hx1 ((Group.isRealElem_iff_eq_one_of_odd_card (Nat.not_even_iff_odd.mp heven)).mp hreal)

/-- Every finite group embeds into a finite group of generalized exponent $2$. -/
theorem exists_injective_monoidHom_finite_hasGenExponent_two (G : Type u) [Group G] [Finite G] :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (φ : G →* H),
      Function.Injective φ ∧ Group.HasGenExponent H 2 := by
  let H := Equiv.Perm (G × Bool)
  have hnt : Nontrivial (G × Bool) := ⟨⟨(1, false), (1, true), by simp⟩⟩
  let φ : G →* H :=
    { toFun := fun g ↦
        { toFun := fun p ↦ (g * p.1, p.2)
          invFun := fun p ↦ (g⁻¹ * p.1, p.2)
          left_inv := fun ⟨y, b⟩ ↦ by simp
          right_inv := fun ⟨y, b⟩ ↦ by simp }
      map_one' := Equiv.ext fun ⟨y, b⟩ ↦ Prod.ext (one_mul y) rfl
      map_mul' := fun g₁ g₂ ↦ Equiv.ext fun ⟨y, b⟩ ↦ Prod.ext (mul_assoc g₁ g₂ y) rfl }
  have hinj : Function.Injective φ := fun g₁ g₂ h ↦ by
    have hpt := congrArg (fun f : H ↦ (f (1, false)).1) h
    change g₁ * 1 = g₂ * 1 at hpt
    simpa using hpt
  exact ⟨H, inferInstance, inferInstance, φ, hinj, hasGenExponent_perm_two⟩

end RealAndSymmetric

section InfiniteDihedral

/-- In the infinite dihedral group `DihedralGroup 0`, the torsion elements are exactly the
elements whose square is $1$. -/
theorem torsionSet_dihedralGroup_zero : torsionSet (DihedralGroup 0) = {g | g ^ 2 = 1} := by
  ext g
  rw [mem_torsionSet_iff, Set.mem_ofPred_eq]
  rcases g with i | i
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
      rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero] at hpow
      injection hpow with hi
      have hi0 : (ZMod.cast i : ℤ) * (n : ℤ) = 0 := by
        simpa using congrArg (ZMod.cast : ZMod 0 → ℤ) hi
      have hiz : (ZMod.cast i : ℤ) = 0 :=
        (Int.mul_eq_zero.mp hi0).resolve_right (Int.natCast_ne_zero.mpr hn.ne')
      have hir : i = 0 := by
        rw [← ZMod.intCast_zmod_cast i, hiz, Int.cast_zero]
      simp [hir]
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, Nat.zero_lt_two, h⟩
  · have hsq : (DihedralGroup.sr i) ^ 2 = 1 := by simp [sq]
    exact iff_of_true (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, Nat.zero_lt_two, hsq⟩) hsq

private lemma isGeneralizedTorsion_and_le_two_dihedralGroup_zero (g : DihedralGroup 0) :
    Group.IsGeneralizedTorsion g ∧ Group.generalizedOrder g ≤ 2 := by
  rcases g with i | i
  · have hprod : Group.evalConjWord
        (fun j : Fin 2 ↦ if (j : ℕ) = 0 then (1 : DihedralGroup 0) else DihedralGroup.sr 0)
        (DihedralGroup.r i) = 1 := by
      rw [Group.evalConjWord_def]
      simp [List.ofFn_succ, DihedralGroup.sr_mul_sr]
    exact ⟨Group.isGeneralizedTorsion_iff.mpr ⟨2, Nat.zero_lt_two, _, hprod⟩,
      Group.generalizedOrder_le_of_evalConjWord_eq_one Nat.zero_lt_two hprod⟩
  · have hprod : Group.evalConjWord (fun _ : Fin 2 ↦ (1 : DihedralGroup 0))
        (DihedralGroup.sr i) = 1 := by
      rw [Group.evalConjWord_def]
      simp [List.ofFn_succ]
    exact ⟨Group.isGeneralizedTorsion_iff.mpr ⟨2, Nat.zero_lt_two, _, hprod⟩,
      Group.generalizedOrder_le_of_evalConjWord_eq_one Nat.zero_lt_two hprod⟩

/-- Every element of the infinite dihedral group `DihedralGroup 0` is generalized torsion. -/
theorem generalizedTorsion_dihedralGroup_zero :
    Group.generalizedTorsion (DihedralGroup 0) = Set.univ :=
  Set.eq_univ_of_forall fun g ↦
    Group.mem_generalizedTorsion_iff.mpr (isGeneralizedTorsion_and_le_two_dihedralGroup_zero g).1

/-- The infinite dihedral group `DihedralGroup 0` has generalized exponent $2$. -/
theorem hasGenExponent_dihedralGroup_zero : Group.HasGenExponent (DihedralGroup 0) 2 := by
  refine ⟨generalizedTorsion_dihedralGroup_zero,
    ⟨Nat.zero_lt_two, fun g ↦ (isGeneralizedTorsion_and_le_two_dihedralGroup_zero g).2⟩,
    fun m hm ↦ ?_⟩
  by_contra! hm2
  have hm1 : m = 1 := by have := hm.1; omega
  have hsr : Group.generalizedOrder (DihedralGroup.sr (0 : ZMod 0)) ≤ 1 := hm1 ▸ hm.2 _
  have hpos : 0 < Group.generalizedOrder (DihedralGroup.sr (0 : ZMod 0)) :=
    Group.generalizedOrder_pos_iff.mpr (isGeneralizedTorsion_and_le_two_dihedralGroup_zero _).1
  have heq1 : Group.generalizedOrder (DihedralGroup.sr (0 : ZMod 0)) = 1 := by omega
  have hsr1 : DihedralGroup.sr (0 : ZMod 0) = 1 := Group.generalizedOrder_eq_one_iff.mp heq1
  rw [DihedralGroup.one_def] at hsr1
  cases hsr1

/-- The generalized exponent of the infinite dihedral group `DihedralGroup 0` is $2$. -/
theorem genExponent_dihedralGroup_zero : Group.genExponent (DihedralGroup 0) = 2 :=
  hasGenExponent_dihedralGroup_zero.genExponent_eq

end InfiniteDihedral

section ProductOneTupleCountOrder

/-- In a finite group $G$, for $g \in C$, the generalized order $o_{\bullet}(g)$ is the least
positive integer $k \ge 1$ such that `prodOneTupleCount C k > 0`. -/
theorem isLeast_prodOneTupleCount_pos_generalizedOrder {G : Type*} [Group G] [Finite G]
    {C : ConjClasses G} {g : G} (hg : g ∈ C.carrier) :
    IsLeast {k : ℕ | 1 ≤ k ∧ 0 < prodOneTupleCount C k} (Group.generalizedOrder g) := by
  have hC : C = ConjClasses.mk g := (ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm
  have hset : {k : ℕ | 1 ≤ k ∧ 0 < prodOneTupleCount C k} =
      {n : ℕ | 0 < n ∧ ∃ f : Fin n → G, Group.evalConjWord f g = 1} := by
    ext k
    simp only [Set.mem_ofPred_eq, prodOneTupleCount_pos_iff, hC,
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Group.evalConjWord_def]
    refine and_congr (by omega) ⟨fun ⟨t, hconj, hprod⟩ ↦ ?_, fun ⟨f, hprod⟩ ↦ ?_⟩
    · have hch : ∀ i : Fin k, ∃ c : G, c⁻¹ * g * c = t i := fun i ↦ by
        obtain ⟨c, hc⟩ := isConj_iff.mp (hconj i).symm
        exact ⟨c⁻¹, by simpa using hc⟩
      refine ⟨fun i ↦ (hch i).choose, ?_⟩
      have hfun : (fun i : Fin k ↦ ((hch i).choose)⁻¹ * g * (hch i).choose) = t :=
        funext fun i ↦ (hch i).choose_spec
      rw [hfun, hprod]
    · refine ⟨fun i ↦ (f i)⁻¹ * g * f i, fun i ↦ ?_, hprod⟩
      exact isConj_iff.mpr ⟨f i, by group⟩
  rw [hset]
  have hg_gt : Group.IsGeneralizedTorsion g :=
    Group.IsGeneralizedTorsion.of_isOfFinOrder (isOfFinOrder_of_finite g)
  refine ⟨⟨Group.generalizedOrder_pos_iff.mpr hg_gt,
    Group.exists_evalConjWord_eq_one_generalizedOrder hg_gt⟩, ?_⟩
  rintro n ⟨hn, f, hf⟩
  exact Group.generalizedOrder_le_of_evalConjWord_eq_one hn hf

/-- In a finite group $G$, for $g \in C$, $o_{\bullet}(g)$ equals the infimum of all $k \ge 1$
with `prodOneTupleCount C k > 0`. -/
theorem generalizedOrder_eq_sInf_prodOneTupleCount {G : Type*} [Group G] [Finite G]
    {C : ConjClasses G} {g : G} (hg : g ∈ C.carrier) :
    Group.generalizedOrder g = sInf {k : ℕ | 1 ≤ k ∧ 0 < prodOneTupleCount C k} :=
  (isLeast_prodOneTupleCount_pos_generalizedOrder hg).csInf_eq.symm

end ProductOneTupleCountOrder

end Papers.arxiv_2302_09589
