module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, Benjamin
   Sambale, "Common transversals and complements in abelian groups", arXiv:2308.06559,
   https://arxiv.org/abs/2308.06559, DOI: https://doi.org/10.1007/s10801-024-01299-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coset.Transversal
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.Torsion

import TauCeti.Algebra.Group.Primary.Card
import TauCeti.GroupTheory.Complement.Local

/-!
# Common Transversals, Common Complements, and Section 2 Reductions

This module establishes the foundational definitions and Section 2 reduction lemmas for common
transversals and common complements in finite abelian groups, following Section 2 of Aivazidis,
Loukaki, and Sambale (`arXiv:2308.06559`):

* `gammaSubgroup`: the subgroup $\Gamma_n(G) = \langle g \in G : g^n = 1 \rangle$ for
  $n \in \mathbb{Z}$, agreeing with `(⊤ : Subgroup G).ohm p 1` when $n = p$.
* `commonTransversals`: the family $\mathcal{T}_G(A)$ of common left coset transversals
  for an indexed family of subgroups $A : \iota \to \mathrm{Subgroup}\; G$.
* `commonComplements`: the family $\mathcal{X}_G(A)$ of common subgroup complements for
  $A : \iota \to \mathrm{Subgroup}\; G$.
* Primary Sylow decomposition for finite abelian groups via `CommGroup.primaryComponent` ($G_p$),
  the canonical direct-product bijection on common complements `commonComplementsPrimaryEquiv`,
  and the subgroup, product, quotient, and Sylow reductions for common transversals and common
  complements.

## Main declarations

* `gammaSubgroup`, `gammaSubgroup_def`, `mem_gammaSubgroup_iff`,
  `gammaSubgroup_natCast_eq_top_ohm`.
* `commonTransversals`, `commonTransversals_def`, `mem_commonTransversals_iff`,
  `mem_commonTransversals_finTwo_iff`.
* `commonComplements`, `commonComplements_def`, `mem_commonComplements_iff`,
  `mem_commonTransversals_of_mem_commonComplements`.
* `natCard_primaryComponent`, `primaryComponent_eq_sylow`, `primaryComponentMulEquiv`,
  `eq_iff_forall_subgroupOf_primaryComponent`,
  `isComplement'_iff_forall_subgroupOf_primaryComponent`, `commonComplementsPrimaryEquiv`,
  `complementPrimaryEquiv`, `sylowTransversalProd_mem_commonTransversals`.
* Section 2 reductions: `preimage_subtype_mem_commonTransversals`,
  `commonTransversals_nonempty_iff_iSup`, `mem_commonTransversals_image_quotient_iff`,
  `commonTransversals_nonempty_iff_quotient`,
  `commonComplements_nonempty_iff_forall_primeFactors`,
  `commonComplements_nonempty_iff_forall_prime`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`):
  - Section 2 notation (`L217–L226`): `gammaSubgroup`, `commonTransversals`, `commonComplements`,
    `CommGroup.primaryComponent`, `primaryComponent_eq_sylow`.
  - `\label{lemma:SubgTrans}`: `preimage_subtype_mem_commonTransversals`,
    `isComplement_preimage_subtype`.
  - `\label{Prop:GisProd}`: `commonTransversals_nonempty_iff_iSup`.
  - `\label{Prop:IntersectionIsTriv}`: `mem_commonTransversals_image_quotient_iff`,
    `mem_commonTransversals_image_quotient_iff_of_ncard`,
    `commonTransversals_nonempty_iff_quotient`.
  - `\label{Lem:Bijection}`: `complementPrimaryEquiv`, `commonComplementsPrimaryEquiv`.
  - `\label{Prop:ReduceToSylow_complements}`: `commonComplements_nonempty_iff_forall_primeFactors`,
    `commonComplements_nonempty_iff_forall_prime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup
open scoped Pointwise

/-! ### Gamma torsion subgroups -/

section GammaSubgroup

/-- The $n$-torsion closure subgroup $\Gamma_n(G) = \langle g \in G : g^n = 1 \rangle$ for an
integer $n \in \mathbb{Z}$. -/
def gammaSubgroup (G : Type*) [Group G] (n : ℤ) : Subgroup G :=
  Subgroup.closure {g : G | g ^ n = 1}

/-- Definitional unfolding of `gammaSubgroup`. -/
theorem gammaSubgroup_def (G : Type*) [Group G] (n : ℤ) :
    gammaSubgroup G n = Subgroup.closure {g : G | g ^ n = 1} := (rfl)

variable {G : Type*} [Group G]

/-- Universal characterization of `gammaSubgroup G n ≤ K`. -/
@[simp, grind =]
theorem gammaSubgroup_le_iff {n : ℤ} {K : Subgroup G} :
    gammaSubgroup G n ≤ K ↔ ∀ g : G, g ^ n = 1 → g ∈ K :=
  closure_le K

/-- Every element satisfying $g^n = 1$ lies in `gammaSubgroup G n`. -/
theorem mem_gammaSubgroup_of_zpow_eq_one {n : ℤ} {g : G} (hg : g ^ n = 1) :
    g ∈ gammaSubgroup G n :=
  subset_closure hg

/-- Negating the exponent preserves $\Gamma_n(G)$. -/
@[simp]
theorem gammaSubgroup_neg (n : ℤ) : gammaSubgroup G (-n) = gammaSubgroup G n := by
  simp only [gammaSubgroup_def, zpow_neg, inv_eq_one]

/-- At exponent $0$, $\Gamma_0(G) = \top$. -/
@[simp]
theorem gammaSubgroup_zero : gammaSubgroup G 0 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  exact mem_gammaSubgroup_of_zpow_eq_one (zpow_zero g)

/-- At exponent $1$, $\Gamma_1(G) = \bot$. -/
@[simp]
theorem gammaSubgroup_one : gammaSubgroup G 1 = ⊥ := by
  rw [eq_bot_iff, gammaSubgroup_le_iff]
  intro g hg
  simpa using hg

/-- For a natural number $p$, $\Gamma_p(G)$ equals the first ohm subgroup `(⊤).ohm p 1`. -/
theorem gammaSubgroup_natCast_eq_top_ohm (p : ℕ) :
    gammaSubgroup G (p : ℤ) = (⊤ : Subgroup G).ohm p 1 := by
  apply le_antisymm
  · rw [gammaSubgroup_le_iff]
    intro g hg
    exact mem_ohm_of_pow_eq_one (mem_top g) (by simpa [pow_one] using hg)
  · rw [ohm_le_iff]
    intro g _ hg
    exact mem_gammaSubgroup_of_zpow_eq_one (by simpa [pow_one] using hg)

/-- Functoriality of `gammaSubgroup` under multiplicative group equivalences. -/
@[simp]
theorem map_coe_equiv_gammaSubgroup {H : Type*} [Group H] (e : G ≃* H) (n : ℤ) :
    (gammaSubgroup G n).map (e : G →* H) = gammaSubgroup H n := by
  apply le_antisymm
  · rw [map_le_iff_le_comap, gammaSubgroup_le_iff]
    intro g hg
    rw [mem_comap]
    exact mem_gammaSubgroup_of_zpow_eq_one (by simp [← map_zpow, hg])
  · rw [gammaSubgroup_le_iff]
    intro h hh
    refine ⟨e.symm h, mem_gammaSubgroup_of_zpow_eq_one ?_, e.apply_symm_apply h⟩
    rw [← map_zpow, hh, map_one]

/-- In a commutative group, `g ∈ gammaSubgroup G n` holds if and only if $g^n = 1$. -/
@[simp, grind =]
theorem mem_gammaSubgroup_iff [IsMulCommutative G] {n : ℤ} {g : G} :
    g ∈ gammaSubgroup G n ↔ g ^ n = 1 := by
  let S : Subgroup G :=
    { carrier := {x : G | x ^ n = 1}
      one_mem' := one_zpow n
      mul_mem' := by
        intro x y hx hy
        open scoped IsMulCommutative in
        exact show (x * y) ^ n = 1 by rw [mul_zpow, hx, hy, mul_one]
      inv_mem' := by
        intro x hx
        exact show x⁻¹ ^ n = 1 by rw [inv_zpow, hx, inv_one] }
  have hS : gammaSubgroup G n = S :=
    le_antisymm (gammaSubgroup_le_iff.mpr fun _ h ↦ h) fun _ h ↦ mem_gammaSubgroup_of_zpow_eq_one h
  exact SetLike.ext_iff.mp hS g

/-- In a commutative group, `g ∈ gammaSubgroup G (n : ℤ)` holds if and only if $g^n = 1$. -/
theorem mem_gammaSubgroup_natCast_iff [IsMulCommutative G] {n : ℕ} {g : G} :
    g ∈ gammaSubgroup G (n : ℤ) ↔ g ^ n = 1 := by
  simp

/-- If the group exponent divides $n$, then `gammaSubgroup G n = ⊤`. -/
theorem gammaSubgroup_eq_top_of_exponent_dvd {n : ℕ} (h : Monoid.exponent G ∣ n) :
    gammaSubgroup G (n : ℤ) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  exact mem_gammaSubgroup_of_zpow_eq_one (by
    rw [zpow_natCast]
    exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp h) g)

end GammaSubgroup

/-! ### Common transversals and common complements -/

section CommonSets

variable {ι G : Type*} [Group G]

/-- The set $\mathcal{T}_G(A)$ of common left coset transversals of an indexed family of
subgroups $A : \iota \to \mathrm{Subgroup}\; G$. -/
def commonTransversals (A : ι → Subgroup G) : Set (Set G) :=
  {T : Set G | ∀ i, IsComplement T (A i : Set G)}

/-- Definitional unfolding of `commonTransversals`. -/
theorem commonTransversals_def (A : ι → Subgroup G) :
    commonTransversals A = {T : Set G | ∀ i, IsComplement T (A i : Set G)} := (rfl)

/-- A subset $T \subseteq G$ lies in $\mathcal{T}_G(A)$ iff $T$ is a left transversal of $A_i$
for every $i \in \iota$. -/
@[simp, grind =]
theorem mem_commonTransversals_iff {A : ι → Subgroup G} {T : Set G} :
    T ∈ commonTransversals A ↔ ∀ i, IsComplement T (A i : Set G) := (Iff.rfl)

/-- The set $\mathcal{X}_G(A)$ of common subgroup complements of an indexed family of subgroups
$A : \iota \to \mathrm{Subgroup}\; G$. -/
def commonComplements (A : ι → Subgroup G) : Set (Subgroup G) :=
  {H : Subgroup G | ∀ i, (A i).IsComplement' H}

/-- Definitional unfolding of `commonComplements`. -/
theorem commonComplements_def (A : ι → Subgroup G) :
    commonComplements A = {H : Subgroup G | ∀ i, (A i).IsComplement' H} := (rfl)

/-- A subgroup $H \le G$ lies in $\mathcal{X}_G(A)$ iff $A_i$ and $H$ are complementary
subgroups in $G$ for every $i \in \iota$. -/
@[simp, grind =]
theorem mem_commonComplements_iff {A : ι → Subgroup G} {H : Subgroup G} :
    H ∈ commonComplements A ↔ ∀ i, (A i).IsComplement' H := (Iff.rfl)

/-- Every common complement in $\mathcal{X}_G(A)$ yields a common transversal in
$\mathcal{T}_G(A)$. -/
theorem mem_commonTransversals_of_mem_commonComplements {A : ι → Subgroup G} {H : Subgroup G}
    (hH : H ∈ commonComplements A) : (H : Set G) ∈ commonTransversals A :=
  fun i ↦ (hH i).symm

/-- Mapping along an index equivalence preserves `commonTransversals`. -/
theorem commonTransversals_reindex {κ : Type*} {A : ι → Subgroup G} (e : κ ≃ ι) (T : Set G) :
    T ∈ commonTransversals (A ∘ e) ↔ T ∈ commonTransversals A :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h k ↦ h (e k)⟩

/-- Mapping along an index equivalence preserves `commonComplements`. -/
theorem commonComplements_reindex {κ : Type*} {A : ι → Subgroup G} (e : κ ≃ ι) (H : Subgroup G) :
    H ∈ commonComplements (A ∘ e) ↔ H ∈ commonComplements A :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h k ↦ h (e k)⟩

/-- For two subgroups $H, K \le G$, membership in `commonTransversals ![H, K]` coincides with
`Subgroup.IsCommonLeftTransversal H K`. -/
theorem mem_commonTransversals_finTwo_iff {H K : Subgroup G} {T : Set G} :
    T ∈ commonTransversals ![H, K] ↔ IsCommonLeftTransversal H K T := by
  simp only [mem_commonTransversals_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, isCommonLeftTransversal_iff]

/-- Left translation by any element of $G$ preserves common left transversals. -/
theorem smul_mem_commonTransversals {A : ι → Subgroup G} {T : Set G}
    (hT : T ∈ commonTransversals A) (g : G) : (g • T) ∈ commonTransversals A := by
  intro i
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro x
  obtain ⟨⟨t, ht⟩, hxt, huniq⟩ :=
    isComplement_iff_existsUnique_inv_mul_mem.mp (hT i) (g⁻¹ * x)
  refine ⟨⟨g * t, Set.smul_mem_smul_set ht⟩, ?_, ?_⟩
  · simpa only [mul_inv_rev, mul_assoc] using hxt
  · rintro ⟨_, ⟨s, hs, rfl⟩⟩ hgs
    have hgs' : s⁻¹ * (g⁻¹ * x) ∈ A i := by
      change (g • s)⁻¹ * x ∈ A i at hgs
      simpa only [smul_eq_mul, mul_inv_rev, mul_assoc] using hgs
    have hs' : s = t := Subtype.ext_iff.mp (huniq ⟨s, hs⟩ hgs')
    exact Subtype.ext (by simp [hs'])

/-- Any subgroup equivalence transports common transversals. -/
theorem image_mem_commonTransversals_of_mulEquiv {H : Type*} [Group H] {A : ι → Subgroup G}
    (e : G ≃* H) {T : Set G} (hT : T ∈ commonTransversals A) :
    (e '' T) ∈ commonTransversals (fun i ↦ (A i).map (e : G →* H)) := by
  intro i
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro h
  obtain ⟨⟨t, ht⟩, hmem, huniq⟩ :=
    isComplement_iff_existsUnique_inv_mul_mem.mp (hT i) (e.symm h)
  refine ⟨⟨e t, ⟨t, ht, rfl⟩⟩, ?_, ?_⟩
  · simp only [coe_map, MonoidHom.coe_ofClass, SetLike.mem_coe, Set.mem_image]
    refine ⟨t⁻¹ * e.symm h, hmem, ?_⟩
    simp
  · rintro ⟨_, ⟨s, hs, rfl⟩⟩ hs_mem
    have hs' : s⁻¹ * e.symm h ∈ A i := by
      change (e s)⁻¹ * h ∈ (e '' (A i : Set G)) at hs_mem
      obtain ⟨a, ha, hae⟩ := hs_mem
      have ha' : s⁻¹ * e.symm h = a :=
        e.injective (by simpa [map_mul, map_inv] using hae.symm)
      exact ha' ▸ ha
    have hst : s = t := Subtype.ext_iff.mp (huniq ⟨s, hs⟩ hs')
    exact Subtype.ext (congrArg e hst)

/-- Any subgroup equivalence transports common complements. -/
theorem map_mem_commonComplements_of_mulEquiv {H : Type*} [Group H] {A : ι → Subgroup G}
    (e : G ≃* H) {K : Subgroup G} (hK : K ∈ commonComplements A) :
    K.map (e : G →* H) ∈ commonComplements (fun i ↦ (A i).map (e : G →* H)) := by
  intro i
  have hcoe' : (K.map (e : G →* H)).IsComplement' ((A i).map (e : G →* H)) := by
    change IsComplement (e '' (K : Set G)) ((A i).map (e : G →* H) : Set H)
    exact image_mem_commonTransversals_of_mulEquiv e (fun j ↦ (hK j).symm) i
  exact Subgroup.IsComplement'.symm hcoe'

/-- Equivalence on `commonComplements` induced by a group isomorphism. -/
def mulEquivCommonComplements {H : Type*} [Group H] (e : G ≃* H) (A : ι → Subgroup G) :
    ↥(commonComplements A) ≃ ↥(commonComplements (fun i ↦ (A i).map (e : G →* H))) where
  toFun K := ⟨K.1.map (e : G →* H), map_mem_commonComplements_of_mulEquiv e K.2⟩
  invFun L :=
    ⟨L.1.map (e.symm : H →* G), fun i ↦ by
      have hi := map_mem_commonComplements_of_mulEquiv e.symm L.2 i
      simpa [Subgroup.map_map] using hi⟩
  left_inv K := Subtype.ext (by simp [Subgroup.map_map])
  right_inv L := Subtype.ext (by simp [Subgroup.map_map])

/-- Any two finite-index subgroups of equal index admit a common left transversal. -/
theorem exists_mem_commonTransversals_pair_of_index_eq {H K : Subgroup G}
    [H.FiniteIndex] [K.FiniteIndex] (hidx : H.index = K.index) :
    ∃ T : Set G, T ∈ commonTransversals ![H, K] ∧ Nat.card T = H.index := by
  obtain ⟨T, -, hcard, hT, -⟩ := exists_isCommonLeftTransversal_of_index_eq hidx
  exact ⟨T, mem_commonTransversals_finTwo_iff.mpr hT, hcard⟩

end CommonSets

/-! ### Section 2 reductions: subgroups, generated product, and quotients -/

section Reductions

variable {G : Type*} [Group G]

/-- Intersecting a transversal of $A$ in $G$ with an intermediate subgroup $H$ containing $A$
produces a transversal of $A$ in $H$. -/
theorem isComplement_preimage_subtype {A H : Subgroup G} (hAH : A ≤ H) {X : Set G}
    (hX : IsComplement X (A : Set G)) :
    IsComplement (H.subtype ⁻¹' X) (A.subgroupOf H : Set H) := by
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro h
  obtain ⟨⟨x, hx⟩, hmem, huniq⟩ := isComplement_iff_existsUnique_inv_mul_mem.mp hX (h : G)
  have hxH : x ∈ H := by
    have hmul : (h : G) * (x⁻¹ * (h : G))⁻¹ ∈ H := H.mul_mem h.2 (H.inv_mem (hAH hmem))
    simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using hmul
  refine ⟨⟨⟨x, hxH⟩, hx⟩, ?_, ?_⟩
  · simpa [mem_subgroupOf] using hmem
  · rintro ⟨⟨y, hyH⟩, hyX⟩ hy_mem
    have hy' : (⟨y, hyX⟩ : X) = ⟨x, hx⟩ :=
      huniq ⟨y, hyX⟩ (by simpa [mem_subgroupOf] using hy_mem)
    have hy_val : y = x := Subtype.ext_iff.mp hy'
    exact Subtype.ext (Subtype.ext hy_val)

/-- If $X$ is a common transversal of $A_i \le H \le G$, then $X \cap H$ is a common transversal
of $A_i$ viewed inside $H$ (`lemma:SubgTrans`). -/
theorem preimage_subtype_mem_commonTransversals {ι : Type*} {A : ι → Subgroup G} {H : Subgroup G}
    (hAH : ∀ i, A i ≤ H) {X : Set G} (hX : X ∈ commonTransversals A) :
    (H.subtype ⁻¹' X) ∈ commonTransversals (fun i ↦ (A i).subgroupOf H) :=
  fun i ↦ isComplement_preimage_subtype (hAH i) (hX i)

end Reductions

section CommReductions

variable {G : Type*} [CommGroup G]

/-- In an abelian group, two subgroups are complements iff they meet trivially and generate
the whole group. -/
private theorem isComplement'_iff_disjoint_and_sup_eq_top {H K : Subgroup G} :
    H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ := by
  rw [← isLocalComplement_top_iff, isLocalComplement_iff, disjoint_iff]

/-- In an abelian group, a subgroup $H$ is a common complement of $A$ iff $H \sqcap A_i = \bot$
and $H \sqcup A_i = \top$ for all $i$. -/
theorem mem_commonComplements_iff_disjoint_and_sup_eq_top {ι : Type*} {A : ι → Subgroup G}
    {H : Subgroup G} :
    H ∈ commonComplements A ↔ ∀ i, Disjoint H (A i) ∧ H ⊔ A i = ⊤ := by
  refine forall_congr' fun i ↦ ?_
  rw [isComplement'_comm]
  exact isComplement'_iff_disjoint_and_sup_eq_top

/-- Common transversals of $A_1, \dots, A_n \le G$ exist in $G$ if and only if they exist in
the generated subgroup $\bigsqcup_i A_i$ (`Prop:GisProd`). -/
theorem commonTransversals_nonempty_iff_iSup {ι : Type*} (A : ι → Subgroup G) :
    (commonTransversals A).Nonempty ↔
      (commonTransversals (fun i ↦ (A i).subgroupOf (⨆ i, A i))).Nonempty := by
  let K : Subgroup G := ⨆ i, A i
  have hAK : ∀ i, A i ≤ K := fun i ↦ le_iSup A i
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨K.subtype ⁻¹' X, preimage_subtype_mem_commonTransversals hAK hX⟩, ?_⟩
  rintro ⟨S, hS⟩
  let T : Set G := Set.range (Quotient.out : G ⧸ K → G)
  have hT : IsComplement T (K : Set G) := by
    rw [isComplement_subgroup_right_iff_existsUnique_quotientGroupMk]
    intro q
    refine ⟨⟨q.out, ⟨q, rfl⟩⟩, QuotientGroup.out_eq' q, ?_⟩
    rintro ⟨_, ⟨r, rfl⟩⟩ hr
    have hqr : r = q := by simpa only [QuotientGroup.out_eq'] using hr
    simp [hqr]
  refine ⟨(K.subtype '' S) * T, fun i ↦ ?_⟩
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  obtain ⟨⟨t, htT⟩, hk_mem, ht_uniq⟩ := isComplement_iff_existsUnique_inv_mul_mem.mp hT g
  obtain ⟨⟨s, hsS⟩, hsa, hs_uniq⟩ :=
    isComplement_iff_existsUnique_inv_mul_mem.mp (hS i) ⟨t⁻¹ * g, hk_mem⟩
  refine ⟨⟨(s : G) * t, Set.mul_mem_mul ⟨s, hsS, rfl⟩ htT⟩, ?_, ?_⟩
  · have hmem' : (s : G)⁻¹ * (t⁻¹ * g) ∈ A i := by simpa [mem_subgroupOf] using hsa
    change ((s : G) * t)⁻¹ * g ∈ A i
    rw [show ((s : G) * t)⁻¹ * g = (s : G)⁻¹ * (t⁻¹ * g) by simp only [mul_inv_rev]; ac_rfl]
    exact hmem'
  · rintro ⟨_, ⟨_, ⟨u, huS, rfl⟩, y, hyT, rfl⟩⟩ hy_mem
    have hxyK : y⁻¹ * g ∈ K := by
      have hprod : ((u : G) * y)⁻¹ * g ∈ A i := hy_mem
      have hmul := K.mul_mem u.2 (hAK i hprod)
      rw [show y⁻¹ * g = (u : G) * (((u : G) * y)⁻¹ * g) by
        simp [mul_inv_rev, mul_comm, mul_left_comm]]
      exact hmul
    have hy_val : y = t := Subtype.ext_iff.mp (ht_uniq ⟨y, hyT⟩ hxyK)
    have hy_mem' : ((u : G) * t)⁻¹ * g ∈ A i := by
      change ((u : G) * y)⁻¹ * g ∈ A i at hy_mem
      rwa [hy_val] at hy_mem
    have hu_mem : u⁻¹ * ⟨t⁻¹ * g, hk_mem⟩ ∈ (A i).subgroupOf K := by
      rw [mem_subgroupOf]
      change (u : G)⁻¹ * (t⁻¹ * g) ∈ A i
      rw [show (u : G)⁻¹ * (t⁻¹ * g) = ((u : G) * t)⁻¹ * g by
        rw [mul_inv_rev, mul_comm t⁻¹ (u : G)⁻¹, mul_assoc]]
      exact hy_mem'
    have hu_val : u = s := Subtype.ext_iff.mp (hs_uniq ⟨u, huS⟩ hu_mem)
    exact Subtype.ext (by simp [hy_val, hu_val])

/-- If $N \le \bigcap_i A_i$ and the quotient map is injective on $S$, then $S$ is a common
transversal of $A_i$ in $G$ iff its image is a common transversal of $A_i / N$ in $G / N$. -/
theorem mem_commonTransversals_image_quotient_iff {ι : Type*} (A : ι → Subgroup G)
    {N : Subgroup G} (hNA : ∀ i, N ≤ A i) {S : Set G}
    (hInj : S.InjOn (QuotientGroup.mk' N)) :
    S ∈ commonTransversals A ↔
      ((QuotientGroup.mk' N) '' S) ∈
        commonTransversals (fun i ↦ (A i).map (QuotientGroup.mk' N)) := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hiff (i : ι) (x g : G) : x⁻¹ * g ∈ A i ↔ (π x)⁻¹ * π g ∈ (A i).map π := by
    constructor
    · intro hx
      exact ⟨x⁻¹ * g, hx, by simp [π]⟩
    · rintro ⟨a, ha, ha_eq⟩
      have hker : a⁻¹ * (x⁻¹ * g) ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π (a⁻¹ * (x⁻¹ * g)) = 1
        rw [map_mul, map_inv, map_mul, map_inv, ha_eq]
        simp
      have h1 : a * (a⁻¹ * (x⁻¹ * g)) ∈ A i := (A i).mul_mem ha (hNA i hker)
      simpa [mul_assoc] using h1
  refine forall_congr' fun i ↦ ?_
  rw [isComplement_iff_existsUnique_inv_mul_mem, isComplement_iff_existsUnique_inv_mul_mem]
  constructor
  · intro h q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨⟨s, hs⟩, hmem, huniq⟩ := h g
    refine ⟨⟨π s, ⟨s, hs, rfl⟩⟩, (hiff i s g).mp hmem, ?_⟩
    rintro ⟨_, ⟨t, ht, rfl⟩⟩ ht_mem
    have ht' : t = s := Subtype.ext_iff.mp (huniq ⟨t, ht⟩ ((hiff i t g).mpr ht_mem))
    exact Subtype.ext (congrArg π ht')
  · intro h g
    obtain ⟨⟨_, ⟨s, hs, rfl⟩⟩, hmem, huniq⟩ := h (π g)
    refine ⟨⟨s, hs⟩, (hiff i s g).mpr hmem, ?_⟩
    rintro ⟨t, ht⟩ ht_mem
    have hqt : (⟨π t, ⟨t, ht, rfl⟩⟩ : ↥(π '' S)) = ⟨π s, ⟨s, hs, rfl⟩⟩ :=
      huniq ⟨π t, ⟨t, ht, rfl⟩⟩ ((hiff i t g).mp ht_mem)
    exact Subtype.ext (hInj ht hs (Subtype.ext_iff.mp hqt))

/-- Cardinality variant of `mem_commonTransversals_image_quotient_iff`: when $S$ is finite and
$|\pi(S)| = |S|$, $S \in \mathcal{T}_G(A)$ iff $\pi(S) \in \mathcal{T}_{G/N}(A/N)$. -/
theorem mem_commonTransversals_image_quotient_iff_of_ncard {ι : Type*} (A : ι → Subgroup G)
    {N : Subgroup G} (hNA : ∀ i, N ≤ A i) {S : Set G} (hS : S.Finite)
    (hcard : ((QuotientGroup.mk' N) '' S).ncard = S.ncard) :
    S ∈ commonTransversals A ↔
      ((QuotientGroup.mk' N) '' S) ∈
        commonTransversals (fun i ↦ (A i).map (QuotientGroup.mk' N)) :=
  mem_commonTransversals_image_quotient_iff A hNA <|
    Set.injOn_of_ncard_image_eq hcard hS

/-- For $N \le \bigcap_i A_i$ in an abelian group $G$, $A_1, \dots, A_n$ admit a common
transversal in $G$ iff $A_1/N, \dots, A_n/N$ admit a common transversal in $G/N$
(`Prop:IntersectionIsTriv`). -/
theorem commonTransversals_nonempty_iff_quotient {ι : Type*} (A : ι → Subgroup G)
    {N : Subgroup G} (hNA : ∀ i, N ≤ A i) :
    (commonTransversals A).Nonempty ↔
      (commonTransversals (fun i ↦ (A i).map (QuotientGroup.mk' N))).Nonempty := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨π '' S, ?_⟩
    rcases isEmpty_or_nonempty ι with hι | hne
    · intro i
      exact hι.elim i
    · obtain ⟨i₀⟩ := hne
      have hInj : S.InjOn π := fun x hx y hy hxy ↦ by
        have hmem : x⁻¹ * y ∈ A i₀ := hNA i₀ <| by
          rw [← QuotientGroup.eq_one_iff]
          change π (x⁻¹ * y) = 1
          rw [map_mul, map_inv, hxy, inv_mul_cancel]
        have hx1 : (⟨x, hx⟩ : S).1⁻¹ * y ∈ A i₀ := by
          simpa using hmem
        have hy1 : (⟨y, hy⟩ : S).1⁻¹ * y ∈ A i₀ := by
          simp
        have hx' : (⟨x, hx⟩ : S) = ⟨y, hy⟩ :=
          (isComplement_iff_existsUnique_inv_mul_mem.mp (hS i₀) y).unique hx1 hy1
        exact Subtype.ext_iff.mp hx'
      exact (mem_commonTransversals_image_quotient_iff A hNA hInj).mp hS
  · rintro ⟨Sbar, hSbar⟩
    let S : Set G := (Quotient.out : G ⧸ N → G) '' Sbar
    have hInj : S.InjOn π := by
      rintro _ ⟨q₁, _, rfl⟩ _ ⟨q₂, _, rfl⟩ hq
      have hq' : q₁ = q₂ := by
        simpa only [π, QuotientGroup.coe_mk', QuotientGroup.out_eq'] using hq
      rw [hq']
    have himg : π '' S = Sbar := by
      ext q
      simp only [S, Set.mem_image, π, QuotientGroup.coe_mk']
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        simpa [QuotientGroup.out_eq'] using hr
      · intro hq
        exact ⟨q.out, ⟨q, hq, rfl⟩, QuotientGroup.out_eq' q⟩
    refine ⟨S, (mem_commonTransversals_image_quotient_iff A hNA hInj).mpr ?_⟩
    rwa [himg]

end CommReductions

/-! ### Primary Sylow decomposition and reduction to $p$-groups -/

section PrimaryReduction

/-- In a finite abelian group $G$, the cardinality of `CommGroup.primaryComponent G p` equals
$p^{v_p(|G|)}$. -/
theorem natCard_primaryComponent (G : Type*) [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) :
    Nat.card (CommGroup.primaryComponent G p) = p ^ (Nat.card G).factorization p := by
  let e : CommGroup.primaryComponent G p ≃ AddCommGroup.primaryComponent (Additive G) p :=
    { toFun := fun x ↦ ⟨Additive.ofMul x.1, x.2⟩
      invFun := fun y ↦ ⟨Additive.toMul y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, TauCeti.AddCommGroup.natCard_primaryComponent (Additive G) hp]
  rfl

/-- In a finite abelian group $G$, the unique Sylow $p$-subgroup coincides with
`CommGroup.primaryComponent G p`. -/
theorem primaryComponent_eq_sylow {G : Type*} [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G) = CommGroup.primaryComponent G p := by
  have hp : p.Prime := Fact.out
  have hP_le : (P : Subgroup G) ≤ CommGroup.primaryComponent G p := by
    intro g hg
    obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  apply eq_of_le_of_card_ge hP_le
  rw [P.card_eq_multiplicity, natCard_primaryComponent G hp,
    Nat.factorization_def _ hp]

private theorem primaryComponents_pairwise_commute (G : Type*) [CommGroup G] :
    Pairwise fun p q : (Nat.card G).primeFactors ↦
      ∀ x y : G, x ∈ CommGroup.primaryComponent G p.1 →
        y ∈ CommGroup.primaryComponent G q.1 → Commute x y :=
  fun _ _ _ x y _ _ ↦ Commute.all x y

private noncomputable def primaryComponentHom (G : Type*) [CommGroup G] :
    (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) →* G :=
  Subgroup.noncommPiCoprod (primaryComponents_pairwise_commute G)

/-- Canonical direct-product isomorphism between the product of the primary components
`CommGroup.primaryComponent G p` over prime divisors $p \mid |G|$ and a finite abelian group
$G$. -/
noncomputable def primaryComponentMulEquiv (G : Type*) [CommGroup G] [Finite G] :
    (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) ≃* G :=
  MulEquiv.ofBijective (primaryComponentHom G) (by
    classical
    let _ := Fintype.ofFinite G
    let _ : ∀ p : (Nat.card G).primeFactors, Fintype (CommGroup.primaryComponent G p.1) :=
      fun _ ↦ Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rw [primaryComponentHom]
      apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
      apply Subgroup.independent_of_coprime_order (primaryComponents_pairwise_commute G)
      rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hq' := Nat.prime_of_mem_primeFactors hq
      rw [← Nat.card_eq_fintype_card, natCard_primaryComponent G hp',
        ← Nat.card_eq_fintype_card, natCard_primaryComponent G hq']
      exact ((Nat.coprime_primes hp' hq').mpr (by simpa using hpq)).pow _ _
    · simp only [← Nat.card_eq_fintype_card]
      calc
        Nat.card (∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) =
            ∏ p : (Nat.card G).primeFactors, Nat.card (CommGroup.primaryComponent G p.1) :=
          Nat.card_pi
        _ = ∏ p : (Nat.card G).primeFactors, p.1 ^ (Nat.card G).factorization p.1 :=
          Finset.prod_congr rfl fun p _ ↦
            natCard_primaryComponent G (Nat.prime_of_mem_primeFactors p.2)
        _ = ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p :=
          Finset.prod_finset_coe (fun p ↦ p ^ (Nat.card G).factorization p) _
        _ = (Nat.card G).factorization.prod (· ^ ·) := rfl
        _ = Nat.card G := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne')

/-- Applying `primaryComponentMulEquiv` multiplies the component elements in $G$. -/
theorem primaryComponentMulEquiv_apply {G : Type*} [CommGroup G] [Finite G]
    (x : ∀ p : (Nat.card G).primeFactors, CommGroup.primaryComponent G p.1) :
    primaryComponentMulEquiv G x = ∏ p : (Nat.card G).primeFactors, (x p : G) := by
  change (primaryComponentHom G) x = _
  rw [primaryComponentHom, Subgroup.noncommPiCoprod_apply, Finset.noncommProd_eq_prod]

/-- Applying `primaryComponentMulEquiv` to a single-prime tuple yields that element. -/
@[simp]
theorem primaryComponentMulEquiv_mulSingle {G : Type*} [CommGroup G] [Finite G]
    [DecidableEq (Nat.card G).primeFactors] (p : (Nat.card G).primeFactors)
    (y : CommGroup.primaryComponent G p.1) :
    primaryComponentMulEquiv G (Pi.mulSingle p y) = (y : G) := by
  change (primaryComponentHom G) (Pi.mulSingle p y) = (y : G)
  rw [primaryComponentHom, Subgroup.noncommPiCoprod_mulSingle]

/-- Applying `(primaryComponentMulEquiv G).symm` to an element of `G_p` returns
`Pi.mulSingle p`. -/
@[simp]
theorem primaryComponentMulEquiv_symm_coe {G : Type*} [CommGroup G] [Finite G]
    [DecidableEq (Nat.card G).primeFactors] (p : (Nat.card G).primeFactors)
    (y : CommGroup.primaryComponent G p.1) :
    (primaryComponentMulEquiv G).symm (y : G) = Pi.mulSingle p y :=
  (primaryComponentMulEquiv G).symm_apply_eq.mpr
    (primaryComponentMulEquiv_mulSingle p y).symm

/-- Every element of a subgroup $H \le G$ has all of its primary components inside $H$. -/
private theorem mem_primaryComponent_part_of_mem {G : Type*} [CommGroup G] [Finite G]
    {H : Subgroup G} {x : G} (hx : x ∈ H) (p : (Nat.card G).primeFactors) :
    ((primaryComponentMulEquiv G).symm x p : G) ∈ H := by
  classical
  let y := (primaryComponentMulEquiv G).symm x
  have hx_eq : x = ∏ q : (Nat.card G).primeFactors, (y q : G) := by
    calc
      x = primaryComponentMulEquiv G y :=
        ((primaryComponentMulEquiv G).apply_symm_apply x).symm
      _ = ∏ q : (Nat.card G).primeFactors, (y q : G) :=
        primaryComponentMulEquiv_apply y
  rcases eq_or_ne (orderOf (y p : G)) 1 with h1 | h1
  · have hy1 : (y p : G) = 1 := orderOf_eq_one_iff.mp h1
    simp [y, hy1]
  · have hgt : 1 < orderOf (y p : G) :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(orderOf_pos _).ne', h1⟩
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hp_Fact : Fact p.1.Prime := ⟨hp⟩
    let m := ∏ q ∈ Finset.univ.erase p, orderOf (y q : G)
    have hcop : Nat.Coprime m (orderOf (y p : G)) := by
      refine Nat.Coprime.prod_left fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hq' : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
      have hq_Fact : Fact q.1.Prime := ⟨hq'⟩
      obtain ⟨a, ha⟩ := CommGroup.mem_primaryComponent_iff_orderOf.mp (y q).2
      obtain ⟨b, hb⟩ := CommGroup.mem_primaryComponent_iff_orderOf.mp (y p).2
      rw [ha, hb]
      exact ((Nat.coprime_primes hq' hp).mpr (Subtype.coe_ne_coe.mpr hqp)).pow a b
    have hpow_m : x ^ m = (y p : G) ^ m := by
      rw [hx_eq, ← Finset.prod_pow, Finset.prod_eq_single p]
      · intro q _ hqp
        exact orderOf_dvd_iff_pow_eq_one.mp
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩))
      · intro hp_mem
        exact (hp_mem (Finset.mem_univ p)).elim
    have hym_mem : (y p : G) ^ m ∈ H := hpow_m ▸ H.pow_mem hx m
    obtain ⟨k, _, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hgt
    have hy_pow : (y p : G) = ((y p : G) ^ m) ^ k := by
      calc
        (y p : G) = (y p : G) ^ 1 := (pow_one _).symm
        _ = (y p : G) ^ (m * k % orderOf (y p : G)) := by rw [hk]
        _ = (y p : G) ^ (m * k) := pow_mod_orderOf (y p : G) (m * k)
        _ = ((y p : G) ^ m) ^ k := pow_mul (y p : G) m k
    exact hy_pow ▸ H.pow_mem hym_mem k

/-- Every subgroup $H$ of a finite abelian group $G$ equals the join of its primary parts
$H \sqcap G_p$ over $p \in (|G|).\mathrm{primeFactors}$. -/
theorem eq_iSup_inf_primaryComponent {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    H = ⨆ p : (Nat.card G).primeFactors, H ⊓ CommGroup.primaryComponent G p.1 := by
  apply le_antisymm
  · intro x hx
    let y := (primaryComponentMulEquiv G).symm x
    have hx_eq : x = ∏ p : (Nat.card G).primeFactors, (y p : G) := by
      calc
        x = primaryComponentMulEquiv G y :=
          ((primaryComponentMulEquiv G).apply_symm_apply x).symm
        _ = ∏ p : (Nat.card G).primeFactors, (y p : G) :=
          primaryComponentMulEquiv_apply y
    rw [hx_eq]
    refine Subgroup.prod_mem _ fun p _ ↦ le_iSup (fun q : (Nat.card G).primeFactors ↦
      H ⊓ CommGroup.primaryComponent G q.1) p ⟨mem_primaryComponent_part_of_mem hx p, (y p).2⟩
  · exact iSup_le fun _ ↦ inf_le_left

/-- Taking the $p$-primary part commutes with joins of subgroups in a finite abelian group. -/
theorem subgroupOf_sup_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (H K : Subgroup G) (p : (Nat.card G).primeFactors) :
    (H ⊔ K).subgroupOf (CommGroup.primaryComponent G p.1) =
      H.subgroupOf (CommGroup.primaryComponent G p.1) ⊔
        K.subgroupOf (CommGroup.primaryComponent G p.1) := by
  classical
  refine le_antisymm ?_
    (sup_le (subgroupOf_mono (CommGroup.primaryComponent G p.1) le_sup_left)
      (subgroupOf_mono (CommGroup.primaryComponent G p.1) le_sup_right))
  intro x hx
  obtain ⟨h, hh, k, hk, hhk⟩ := Subgroup.mem_sup.mp (mem_subgroupOf.mp hx)
  let eG := primaryComponentMulEquiv G
  let hp : CommGroup.primaryComponent G p.1 := eG.symm h p
  let kp : CommGroup.primaryComponent G p.1 := eG.symm k p
  have hhp : hp ∈ H.subgroupOf (CommGroup.primaryComponent G p.1) :=
    mem_subgroupOf.mpr (mem_primaryComponent_part_of_mem hh p)
  have hkp : kp ∈ K.subgroupOf (CommGroup.primaryComponent G p.1) :=
    mem_subgroupOf.mpr (mem_primaryComponent_part_of_mem hk p)
  have hprod : hp * kp = x := by
    have hmul : eG.symm (h * k) p = hp * kp := map_mul eG.symm h k |> fun h' ↦ congrFun h' p
    have hx_e : eG.symm (x : G) p = x := by
      simp [eG]
    rw [hhk, hx_e] at hmul
    exact hmul.symm
  rw [← hprod]
  exact mul_mem (mem_sup_left hhp) (mem_sup_right hkp)

/-- Two subgroups of a finite abelian group coincide iff their intersections with every primary
component coincide. -/
theorem eq_iff_forall_subgroupOf_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (H K : Subgroup G) :
    H = K ↔ ∀ p : (Nat.card G).primeFactors,
      H.subgroupOf (CommGroup.primaryComponent G p.1) =
        K.subgroupOf (CommGroup.primaryComponent G p.1) := by
  constructor
  · rintro rfl _; rfl
  · intro hp
    have hinf (p : (Nat.card G).primeFactors) :
        H ⊓ CommGroup.primaryComponent G p.1 = K ⊓ CommGroup.primaryComponent G p.1 := by
      have hm := congrArg (Subgroup.map (CommGroup.primaryComponent G p.1).subtype) (hp p)
      rwa [subgroupOf_map_subtype, subgroupOf_map_subtype] at hm
    rw [eq_iSup_inf_primaryComponent H, eq_iSup_inf_primaryComponent K]
    exact iSup_congr hinf

/-- Every subgroup $H$ of a finite abelian group $G$ is isomorphic to the direct product of its
primary parts `H.subgroupOf (CommGroup.primaryComponent G p)`. -/
noncomputable def subgroupPrimaryMulEquiv {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    (∀ p : (Nat.card G).primeFactors, ↥(H.subgroupOf (CommGroup.primaryComponent G p.1))) ≃* H := by
  classical
  let eG := primaryComponentMulEquiv G
  refine
    { toFun := fun x ↦ ⟨eG fun p ↦ (x p).1, by
        rw [primaryComponentMulEquiv_apply]
        exact Subgroup.prod_mem H fun p _ ↦ (x p).2⟩
      invFun := fun h p ↦ ⟨eG.symm (h : G) p, mem_primaryComponent_part_of_mem h.2 p⟩
      left_inv := fun x ↦ by
        ext p
        change (eG.symm (eG fun q ↦ (x q).1) p : G) = (x p).1
        rw [eG.symm_apply_apply]
      right_inv := fun h ↦ by
        ext
        exact eG.apply_symm_apply (h : G)
      map_mul' := fun x y ↦ by
        ext
        exact eG.map_mul (fun p ↦ (x p).1) (fun p ↦ (y p).1) }

/-- Cardinality of a subgroup $H \le G$ in a finite abelian group equals the product of the
cardinalities of its primary parts. -/
theorem natCard_eq_prod_natCard_subgroupOf_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) :
    Nat.card H = ∏ p : (Nat.card G).primeFactors,
      Nat.card (H.subgroupOf (CommGroup.primaryComponent G p.1)) := by
  rw [← Nat.card_congr (subgroupPrimaryMulEquiv H).toEquiv, Nat.card_pi]

/-- A subgroup $H$ complements $A$ in a finite abelian group $G$ iff $H_p$ complements $A_p$ in
$G_p$ for every prime factor $p$ of $|G|$. -/
theorem isComplement'_iff_forall_subgroupOf_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (A H : Subgroup G) :
    A.IsComplement' H ↔ ∀ p : (Nat.card G).primeFactors,
      (A.subgroupOf (CommGroup.primaryComponent G p.1)).IsComplement'
        (H.subgroupOf (CommGroup.primaryComponent G p.1)) := by
  simp_rw [isComplement'_iff_disjoint_and_sup_eq_top, disjoint_iff, forall_and]
  apply and_congr
  · rw [eq_iff_forall_subgroupOf_primaryComponent (A ⊓ H) ⊥]
    refine forall_congr' fun p ↦ ?_
    rw [subgroupOf, Subgroup.comap_inf, bot_subgroupOf]
    rfl
  · rw [eq_iff_forall_subgroupOf_primaryComponent (A ⊔ H) ⊤]
    refine forall_congr' fun p ↦ ?_
    rw [subgroupOf_sup_primaryComponent, top_subgroupOf]

/-- Membership characterization of the join of primary subgroups $\bigsqcup_p H_p$. -/
theorem mem_iSup_map_primaryComponent_iff {G : Type*} [CommGroup G] [Finite G]
    (H : ∀ p : (Nat.card G).primeFactors, Subgroup (CommGroup.primaryComponent G p.1))
    {x : G} :
    x ∈ (⨆ p : (Nat.card G).primeFactors,
        (H p).map (CommGroup.primaryComponent G p.1).subtype) ↔
      ∀ p : (Nat.card G).primeFactors, (primaryComponentMulEquiv G).symm x p ∈ H p := by
  classical
  let eG := primaryComponentMulEquiv G
  let K : Subgroup G :=
    ⨆ p : (Nat.card G).primeFactors, (H p).map (CommGroup.primaryComponent G p.1).subtype
  let S : Subgroup G := (Subgroup.pi Set.univ fun p ↦ H p).map eG.toMonoidHom
  have hKS : K = S := by
    apply le_antisymm
    · refine iSup_le fun p ↦ map_le_iff_le_comap.mpr fun y hy ↦ ?_
      refine ⟨Pi.mulSingle p y, fun q _ ↦ ?_, ?_⟩
      · rcases eq_or_ne q p with rfl | hqp
        · simpa using hy
        · simp [Pi.mulSingle_eq_of_ne hqp]
      · exact primaryComponentMulEquiv_mulSingle p y
    · refine map_le_iff_le_comap.mpr fun y hy ↦ ?_
      change eG y ∈ K
      rw [primaryComponentMulEquiv_apply]
      refine Subgroup.prod_mem K fun p _ ↦ le_iSup (fun q : (Nat.card G).primeFactors ↦
        (H q).map (CommGroup.primaryComponent G q.1).subtype) p ⟨y p, hy p (Set.mem_univ p), rfl⟩
  change x ∈ K ↔ _
  rw [hKS]
  constructor
  · rintro ⟨y, hy, hyx⟩ p
    have hy' : eG.symm x = y := eG.symm_apply_eq.mpr hyx.symm
    rw [hy']
    exact hy p (Set.mem_univ p)
  · intro hx
    exact ⟨eG.symm x, fun p _ ↦ hx p, eG.apply_symm_apply x⟩

/-- Restricting the join $\bigsqcup_p H_p$ back to $G_q$ recovers $H_q$. -/
theorem subgroupOf_iSup_map_primaryComponent {G : Type*} [CommGroup G] [Finite G]
    (H : ∀ p : (Nat.card G).primeFactors, Subgroup (CommGroup.primaryComponent G p.1))
    (q : (Nat.card G).primeFactors) :
    (⨆ p : (Nat.card G).primeFactors,
        (H p).map (CommGroup.primaryComponent G p.1).subtype).subgroupOf
        (CommGroup.primaryComponent G q.1) = H q := by
  classical
  ext x
  rw [mem_subgroupOf, mem_iSup_map_primaryComponent_iff]
  constructor
  · intro hx
    simpa using hx q
  · intro hx p
    rw [primaryComponentMulEquiv_symm_coe]
    rcases eq_or_ne p q with rfl | hpq
    · simpa using hx
    · simp [Pi.mulSingle_eq_of_ne hpq]

/-- Reconstruct a common complement in $G$ from primary complements $H_p \in \mathcal{X}_{G_p}(A_p)$
via direct product. -/
theorem iSup_primaryComponent_mem_commonComplements {ι G : Type*} [CommGroup G] [Finite G]
    (A : ι → Subgroup G)
    (H : ∀ p : (Nat.card G).primeFactors, Subgroup (CommGroup.primaryComponent G p.1))
    (hH : ∀ p, H p ∈ commonComplements
      (fun i ↦ (A i).subgroupOf (CommGroup.primaryComponent G p.1))) :
    (⨆ p : (Nat.card G).primeFactors,
      (H p).map (CommGroup.primaryComponent G p.1).subtype) ∈ commonComplements A := by
  intro i
  rw [isComplement'_iff_forall_subgroupOf_primaryComponent]
  intro p
  rw [subgroupOf_iSup_map_primaryComponent]
  exact hH p i

/-- Canonical bijection between $\mathcal{X}_G(A)$ and
$\prod_{p \mid |G|} \mathcal{X}_{G_p}(A_p)$ (`Lem:Bijection`). -/
noncomputable def commonComplementsPrimaryEquiv {ι G : Type*} [CommGroup G] [Finite G]
    (A : ι → Subgroup G) :
    ↥(commonComplements A) ≃
      ∀ p : (Nat.card G).primeFactors,
        ↥(commonComplements (fun i ↦ (A i).subgroupOf (CommGroup.primaryComponent G p.1))) where
  toFun H p :=
    ⟨H.1.subgroupOf (CommGroup.primaryComponent G p.1), fun i ↦
      (isComplement'_iff_forall_subgroupOf_primaryComponent (A i) H.1).mp (H.2 i) p⟩
  invFun H :=
    ⟨⨆ p : (Nat.card G).primeFactors, (H p).1.map (CommGroup.primaryComponent G p.1).subtype,
      iSup_primaryComponent_mem_commonComplements A (fun p ↦ (H p).1) fun p ↦ (H p).2⟩
  left_inv H := Subtype.ext <| (eq_iff_forall_subgroupOf_primaryComponent _ _).mpr fun p ↦
    subgroupOf_iSup_map_primaryComponent (fun _ ↦ (H.1.subgroupOf _)) p
  right_inv H := funext fun p ↦
    Subtype.ext (subgroupOf_iSup_map_primaryComponent (fun q ↦ (H q).1) p)

/-- Canonical bijection between the complements of a single subgroup $A \le G$ and the product
of complements of its primary parts $A_p \le G_p$ (`Lem:Bijection`). -/
noncomputable def complementPrimaryEquiv {G : Type*} [CommGroup G] [Finite G] (A : Subgroup G) :
    {H : Subgroup G // A.IsComplement' H} ≃
      ∀ p : (Nat.card G).primeFactors,
        {H : Subgroup (CommGroup.primaryComponent G p.1) //
          (A.subgroupOf (CommGroup.primaryComponent G p.1)).IsComplement' H} :=
  ((Equiv.subtypeEquivRight fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h ()⟩).trans
    (commonComplementsPrimaryEquiv fun _ : Unit ↦ A)).trans
    (Equiv.piCongrRight fun _ ↦
      Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩)

/-- Common complements of $A_1, \dots, A_n \le G$ exist in $G$ if and only if their Sylow
$p$-subgroups share a common complement in $G_p$ for all prime factors $p$ of $|G|$
(`Prop:ReduceToSylow_complements`). -/
theorem commonComplements_nonempty_iff_forall_primeFactors {ι G : Type*} [CommGroup G] [Finite G]
    (A : ι → Subgroup G) :
    (commonComplements A).Nonempty ↔
      ∀ p : (Nat.card G).primeFactors,
        (commonComplements
          (fun i ↦ (A i).subgroupOf (CommGroup.primaryComponent G p.1))).Nonempty := by
  have h1 : (commonComplements A).Nonempty ↔ Nonempty ↥(commonComplements A) :=
    Set.nonempty_coe_sort.symm
  rw [h1, (commonComplementsPrimaryEquiv A).nonempty_congr]
  constructor
  · rintro ⟨f⟩ p
    exact ⟨(f p).1, (f p).2⟩
  · intro h
    choose f hf using h
    exact ⟨fun p ↦ ⟨f p, hf p⟩⟩

/-- Variant of `commonComplements_nonempty_iff_forall_primeFactors` quantified over all primes $p$
dividing $|G|$. -/
theorem commonComplements_nonempty_iff_forall_prime {ι G : Type*} [CommGroup G] [Finite G]
    (A : ι → Subgroup G) :
    (commonComplements A).Nonempty ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.card G →
        (commonComplements
          (fun i ↦ (A i).subgroupOf (CommGroup.primaryComponent G p))).Nonempty := by
  rw [commonComplements_nonempty_iff_forall_primeFactors]
  constructor
  · intro h p hp hdvd
    exact h ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, Nat.card_pos.ne'⟩⟩
  · rintro h ⟨p, hp⟩
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- The direct product of primary common transversals in $G_p$ is a common transversal in $G$. -/
theorem sylowTransversalProd_mem_commonTransversals {ι G : Type*} [CommGroup G] [Finite G]
    (A : ι → Subgroup G)
    (T : ∀ p : (Nat.card G).primeFactors, Set (CommGroup.primaryComponent G p.1))
    (hT : ∀ p, T p ∈ commonTransversals
      (fun i ↦ (A i).subgroupOf (CommGroup.primaryComponent G p.1))) :
    (primaryComponentMulEquiv G '' Set.univ.pi T) ∈ commonTransversals A := by
  classical
  let eG := primaryComponentMulEquiv G
  have hmem (i : ι) (x : G) :
      x ∈ A i ↔ ∀ p : (Nat.card G).primeFactors,
        eG.symm x p ∈ (A i).subgroupOf (CommGroup.primaryComponent G p.1) := by
    constructor
    · intro hx p
      exact mem_subgroupOf.mpr (mem_primaryComponent_part_of_mem hx p)
    · intro hp
      have hx_eq : x = ∏ p : (Nat.card G).primeFactors, (eG.symm x p : G) := by
        calc
          x = eG (eG.symm x) := (eG.apply_symm_apply x).symm
          _ = ∏ p : (Nat.card G).primeFactors, (eG.symm x p : G) :=
            primaryComponentMulEquiv_apply _
      rw [hx_eq]
      exact Subgroup.prod_mem (A i) fun p _ ↦ mem_subgroupOf.mp (hp p)
  intro i
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  have h_comp (p : (Nat.card G).primeFactors) :=
    isComplement_iff_existsUnique_inv_mul_mem.mp (hT p i) (eG.symm g p)
  choose s hs_mem using fun p ↦ (h_comp p).exists
  have hs_uniq : ∀ p (u : CommGroup.primaryComponent G p.1) (hu : u ∈ T p),
      u⁻¹ * eG.symm g p ∈ (A i).subgroupOf (CommGroup.primaryComponent G p.1) →
        u = (s p : CommGroup.primaryComponent G p.1) := by
    intro p u hu hu_mem
    have h1 := (h_comp p).unique (y₁ := ⟨u, hu⟩) (y₂ := s p) hu_mem (hs_mem p)
    exact congrArg Subtype.val h1
  refine ⟨⟨eG fun p ↦ (s p : CommGroup.primaryComponent G p.1),
      ⟨fun p ↦ (s p : CommGroup.primaryComponent G p.1), fun p _ ↦ (s p).2, rfl⟩⟩, ?_, ?_⟩
  · change (eG fun p ↦ (s p : CommGroup.primaryComponent G p.1))⁻¹ * g ∈ A i
    rw [hmem]
    intro p
    simpa [map_mul, map_inv] using hs_mem p
  · rintro ⟨_, ⟨s', hs', rfl⟩⟩ hs'_mem
    change (eG s')⁻¹ * g ∈ A i at hs'_mem
    rw [hmem] at hs'_mem
    have hs'_eq : s' = fun p ↦ (s p : CommGroup.primaryComponent G p.1) :=
      funext fun p ↦ hs_uniq p (s' p) (hs' p (Set.mem_univ p))
        (by simpa [map_mul, map_inv] using hs'_mem p)
    exact Subtype.ext (congrArg eG hs'_eq)

end PrimaryReduction

end Papers.arxiv_2308_06559
