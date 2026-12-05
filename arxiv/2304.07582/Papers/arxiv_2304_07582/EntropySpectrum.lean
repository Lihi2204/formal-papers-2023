module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2304_07582.FreeExtensionSFT
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup

/-!
# SFT Entropy Spectra on Locally Finite Groups and Group Typicality

This module formalizes the group-theoretic notions of atypical, typical, and locally typical groups
together with the classification of the subshift-of-finite-type (SFT) topological entropy spectrum
`sftEntropySet G` for locally finite groups and the exact entropy spectrum of the countable direct
sum `Multiplicative (ℕ →₀ ZMod 2)` from Raymond's *Shifts of Finite Type on Locally Finite Groups*
(`main.tex`, `arXiv:2304.07582`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07582».IsAtypical`, `Papers.«arxiv-2304.07582».IsTypical`, and
  `Papers.«arxiv-2304.07582».IsLocallyTypical`: atypical (infinite torsion), typical, and locally
  typical groups, together with `Papers.«arxiv-2304.07582».isLocallyTypical_iff_forall_fg`,
  `Papers.«arxiv-2304.07582».IsLocallyTypical.subgroup`,
  `Papers.«arxiv-2304.07582».isLocallyTypical_congr`,
  `Papers.«arxiv-2304.07582».isLocallyTypical_of_isLocallyFinite`,
  `Papers.«arxiv-2304.07582».isLocallyTypical_of_commGroup`, and concrete witnesses on
  `Multiplicative (ℕ →₀ ZMod 2)`, `Multiplicative ℤ`, and `Multiplicative (ZMod 2)`.
* `Papers.«arxiv-2304.07582».ratLogSet` and `Papers.«arxiv-2304.07582».finiteSubgroupLogSet`:
  the rational-logarithm set $\mathbb{Q}^+_{\log} = \{\log n / m : n, m \in \mathbb{N}_{>0}\}$ and
  the finite-subgroup logarithm set
  $\{\log n / |H| : H \le G\text{ finite}, n \in \mathbb{N}_{>0}\}$, with
  `Papers.«arxiv-2304.07582».finiteSubgroupLogSet_congr` and
  `Papers.«arxiv-2304.07582».finiteSubgroupLogSet_subset_ratLogSet`.
* `Papers.«arxiv-2304.07582».isOfFiniteType_of_finite_group`,
  `Papers.«arxiv-2304.07582».sftEntropySet_eq_finiteSubgroupLogSet`, and
  `Papers.«arxiv-2304.07582».sftEntropySet_subset_ratLogSet_of_isLocallyFinite`: every subshift on
  a finite group over a finite discrete inhabited alphabet is of finite type, and for any locally
  finite group `G`, `sftEntropySet G = finiteSubgroupLogSet G ⊆ ratLogSet`.
* `Papers.«arxiv-2304.07582».isLocallyFinite_multiplicative_finsupp_zmod_two`,
  `Papers.«arxiv-2304.07582».sftEntropySet_multiplicative_finsupp_zmod_two`, and
  `Papers.«arxiv-2304.07582».sftEntropySet_multiplicative_finsupp_zmod_two_ssubset_ratLogSet`:
  exact SFT entropy spectrum of $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ and its
  strict inclusion in $\mathbb{Q}^+_{\log}$.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 1, lines 34--42 ($G = \bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$):
    `isLocallyFinite_multiplicative_finsupp_zmod_two`,
    `sftEntropySet_multiplicative_finsupp_zmod_two`.
  - Section 1, lines 84--91 (unnumbered Corollary at line 86) & Section 2.1, line 109 (atypical,
    typical, and locally typical groups): `IsAtypical`, `IsTypical`, `IsLocallyTypical`,
    `isLocallyTypical_iff_forall_fg`, `isLocallyTypical_of_isLocallyFinite`,
    `isLocallyTypical_of_commGroup`, `sftEntropySet_eq_finiteSubgroupLogSet`.
  - Section 4.2.3 (`\label{LF-sft_ent}`), `\label{ffe_entropies}` (lines 1004--1036):
    `ratLogSet`, `finiteSubgroupLogSet`, `finiteSubgroupLogSet_subset_ratLogSet`,
    `isOfFiniteType_of_finite_group`, `sftEntropySet_eq_finiteSubgroupLogSet`,
    `sftEntropySet_subset_ratLogSet_of_isLocallyFinite`,
    `sftEntropySet_multiplicative_finsupp_zmod_two_ssubset_ratLogSet`.

-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics FullShift Filter Set
open scoped BigOperators Pointwise symmDiff Topology

/-! ### 1. Atypical, typical, and locally typical groups -/

section Defs

variable (G : Type*) [Group G]

/-- A group `G` is **atypical** if it is both a torsion group (`IsMulTorsion G`) and infinite. -/
def IsAtypical : Prop := IsMulTorsion G ∧ Infinite G

/-- Definitional expansion of `IsAtypical`. -/
theorem isAtypical_def : IsAtypical G = (IsMulTorsion G ∧ Infinite G) := by rfl

/-- A group `G` is **typical** if it is not atypical, i.e., it is either finite or non-torsion. -/
def IsTypical : Prop := ¬ IsAtypical G

/-- Definitional expansion of `IsTypical`. -/
theorem isTypical_def : IsTypical G = ¬ IsAtypical G := by rfl

/-- A group `G` is **locally typical** if the subgroup generated by every finite subset of `G` is
typical. -/
def IsLocallyTypical : Prop := ∀ F : Finset G, IsTypical (Subgroup.closure (F : Set G))

/-- Definitional expansion of `IsLocallyTypical`. -/
theorem isLocallyTypical_def :
    IsLocallyTypical G = ∀ F : Finset G, IsTypical (Subgroup.closure (F : Set G)) := by rfl

end Defs

section TypicalityBasic

variable {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem isAtypical_iff : IsAtypical G ↔ IsMulTorsion G ∧ Infinite G := by rfl

/-- An atypical group is a torsion group. -/
theorem IsAtypical.isMulTorsion (h : IsAtypical G) : IsMulTorsion G :=
  (isAtypical_iff.mp h).1

/-- An atypical group is infinite. -/
theorem IsAtypical.infinite (h : IsAtypical G) : Infinite G :=
  (isAtypical_iff.mp h).2

/-- Characterization of `IsTypical G` as `¬ (IsMulTorsion G ∧ Infinite G)`. -/
@[grind =]
theorem isTypical_iff : IsTypical G ↔ ¬ (IsMulTorsion G ∧ Infinite G) := by rfl

/-- Characterization of `IsTypical G` as `¬ IsAtypical G`. -/
theorem isTypical_iff_not_isAtypical : IsTypical G ↔ ¬ IsAtypical G := by rfl

/-- A group is typical if and only if it is finite or not a torsion group. -/
theorem isTypical_iff_finite_or_not_isMulTorsion :
    IsTypical G ↔ Finite G ∨ ¬ IsMulTorsion G := by
  rw [isTypical_iff, not_and_or, not_infinite_iff_finite, or_comm]

/-- A group is typical if and only if it is finite or possesses an element of infinite order. -/
theorem isTypical_iff_finite_or_exists_not_isOfFinOrder :
    IsTypical G ↔ Finite G ∨ ∃ g : G, ¬ IsOfFinOrder g := by
  rw [isTypical_iff_finite_or_not_isMulTorsion, not_isMulTorsion_iff]

/-- Every finite group is typical. -/
theorem IsTypical.of_finite [Finite G] : IsTypical G :=
  isTypical_iff_finite_or_not_isMulTorsion.mpr (Or.inl inferInstance)

/-- Every non-torsion group is typical. -/
theorem IsTypical.of_not_isMulTorsion (h : ¬ IsMulTorsion G) : IsTypical G :=
  isTypical_iff_finite_or_not_isMulTorsion.mpr (Or.inr h)

private lemma isMulTorsion_congr (e : G ≃* H) : IsMulTorsion G ↔ IsMulTorsion H := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h (e.symm y))
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, by rw [← e.apply_symm_apply y, ← map_pow, hpow, map_one]⟩
  · obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h (e x))
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, e.injective (by rw [map_pow, hpow, map_one])⟩

/-- Group atypicality is invariant under multiplicative isomorphism. -/
theorem isAtypical_congr (e : G ≃* H) : IsAtypical G ↔ IsAtypical H := by
  rw [isAtypical_iff, isAtypical_iff, isMulTorsion_congr e, e.toEquiv.infinite_iff]

/-- Group typicality is invariant under multiplicative isomorphism. -/
theorem isTypical_congr (e : G ≃* H) : IsTypical G ↔ IsTypical H := by
  rw [isTypical_iff_not_isAtypical, isTypical_iff_not_isAtypical, isAtypical_congr e]

@[simp, grind =]
theorem isLocallyTypical_iff :
    IsLocallyTypical G ↔ ∀ F : Finset G, IsTypical (Subgroup.closure (F : Set G)) := by rfl

/-- A group is locally typical if and only if every finitely generated subgroup is typical. -/
theorem isLocallyTypical_iff_forall_fg :
    IsLocallyTypical G ↔ ∀ K : Subgroup G, Group.FG K → IsTypical K := by
  classical
  refine ⟨fun hG K hK ↦ ?_, fun h F ↦ h _ inferInstance⟩
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff K).mp ((Group.fg_iff_subgroup_fg K).mp hK)
  rw [← hs, ← hfin.coe_toFinset]
  exact hG hfin.toFinset

/-- Every subgroup of a locally typical group is locally typical. -/
theorem IsLocallyTypical.subgroup (hG : IsLocallyTypical G) (K : Subgroup G) :
    IsLocallyTypical K := by
  intro F
  let E : Finset G := F.map ⟨Subtype.val, Subtype.val_injective⟩
  let L : Subgroup K := Subgroup.closure (F : Set K)
  have hmap : L.map K.subtype = Subgroup.closure (E : Set G) := by
    rw [MonoidHom.map_closure, Finset.coe_map]
    rfl
  let e : L ≃* L.map K.subtype :=
    MulEquiv.ofBijective (K.subtype.subgroupMap L)
      ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : L.map K.subtype ↦ z.1) hxy)),
        MonoidHom.subgroupMap_surjective _ _⟩
  exact (isTypical_congr e).mpr (hmap ▸ hG E)

private lemma isLocallyTypical_of_mulEquiv (e : G ≃* H) (hG : IsLocallyTypical G) :
    IsLocallyTypical H := by
  intro F
  let E : Finset G := F.map e.symm.toEquiv.toEmbedding
  have hmap : (Subgroup.closure (E : Set G)).map e.toMonoidHom = Subgroup.closure (F : Set H) := by
    rw [MonoidHom.map_closure, Finset.coe_map]
    congr 1
    ext b
    simp only [Set.mem_image, Equiv.toEmbedding_apply, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxb⟩ ↦ hxb ▸ (e.apply_symm_apply x).symm ▸ hx,
      fun hb ↦ ⟨e.symm b, ⟨b, hb, rfl⟩, e.apply_symm_apply b⟩⟩
  let S : Subgroup G := Subgroup.closure (E : Set G)
  let eSub : S ≃* S.map e.toMonoidHom :=
    MulEquiv.ofBijective (e.toMonoidHom.subgroupMap S)
      ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg (fun z : S.map e.toMonoidHom ↦ z.1) hxy)),
        MonoidHom.subgroupMap_surjective _ _⟩
  exact hmap ▸ (isTypical_congr eSub).mp (hG E)

/-- Local typicality is invariant under multiplicative isomorphism. -/
theorem isLocallyTypical_congr (e : G ≃* H) : IsLocallyTypical G ↔ IsLocallyTypical H :=
  ⟨isLocallyTypical_of_mulEquiv e, isLocallyTypical_of_mulEquiv e.symm⟩

/-- Every locally finite group is locally typical, since all its finitely generated subgroups are
finite. -/
theorem isLocallyTypical_of_isLocallyFinite [TauCeti.Group.IsLocallyFinite G] :
    IsLocallyTypical G := fun F ↦
  isTypical_iff_finite_or_not_isMulTorsion.mpr
    (Or.inl (TauCeti.Group.IsLocallyFinite.finite_closure_finset F))

end TypicalityBasic

/-- Every commutative group is locally typical: any finitely generated torsion commutative subgroup
is locally finite via `TauCeti.Group.isLocallyFinite_iff_isMulTorsion`, hence finite. -/
theorem isLocallyTypical_of_commGroup (G : Type*) [CommGroup G] : IsLocallyTypical G := by
  classical
  intro F
  let H : Subgroup G := Subgroup.closure (F : Set G)
  rw [isTypical_iff_finite_or_not_isMulTorsion]
  by_cases htor : IsMulTorsion H
  · have hlf : TauCeti.Group.IsLocallyFinite H :=
      TauCeti.Group.isLocallyFinite_iff_isMulTorsion.mpr htor
    let S : Finset H := F.attach.image fun g ↦ ⟨g.1, Subgroup.subset_closure g.2⟩
    have hle : H ≤ Subgroup.map H.subtype (Subgroup.closure (S : Set H)) :=
      (Subgroup.closure_le _).mpr fun g hg ↦
        ⟨⟨g, Subgroup.subset_closure hg⟩, Subgroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
    have hS : Subgroup.closure (S : Set H) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rcases hle x.2 with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    have hfinS : Finite (Subgroup.closure (S : Set H)) := hlf.finite_closure_finset S
    have hfinTop : Finite (⊤ : Subgroup H) := hS ▸ hfinS
    exact Or.inl (Finite.of_equiv (⊤ : Subgroup H) Subgroup.topEquiv.toEquiv)
  · exact Or.inr htor

section TypicalityWitnesses

private lemma pow_two_eq_one_multiplicative_finsupp_zmod_two
    (g : Multiplicative (ℕ →₀ ZMod 2)) : g ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  ext i
  simp only [toAdd_pow, toAdd_one, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]

private lemma isMulTorsion_multiplicative_finsupp_zmod_two :
    IsMulTorsion (Multiplicative (ℕ →₀ ZMod 2)) := fun g ↦
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, pow_two_eq_one_multiplicative_finsupp_zmod_two g⟩

private lemma infinite_multiplicative_finsupp_zmod_two :
    Infinite (Multiplicative (ℕ →₀ ZMod 2)) :=
  Infinite.of_injective
    (fun n : ℕ ↦ Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2))) fun m n h ↦ by
      have h' := congrArg (fun g : Multiplicative (ℕ →₀ ZMod 2) ↦ g.toAdd m) h
      simp only [toAdd_ofAdd, Finsupp.single_apply] at h'
      by_contra hne
      rw [ite_eq_right (Ne.symm hne)] at h'
      exact absurd h' (by decide)

/-- Positive witness on a nontrivial carrier: `Multiplicative (ℕ →₀ ZMod 2)` is atypical. -/
theorem isAtypical_multiplicative_finsupp_zmod_two :
    IsAtypical (Multiplicative (ℕ →₀ ZMod 2)) :=
  ⟨isMulTorsion_multiplicative_finsupp_zmod_two, infinite_multiplicative_finsupp_zmod_two⟩

/-- Negative witness on a nontrivial carrier: `Multiplicative (ℕ →₀ ZMod 2)` is not typical. -/
theorem not_isTypical_multiplicative_finsupp_zmod_two :
    ¬ IsTypical (Multiplicative (ℕ →₀ ZMod 2)) :=
  not_not.mpr isAtypical_multiplicative_finsupp_zmod_two

/-- Positive witness on an infinite nontrivial carrier: `Multiplicative ℤ` is typical. -/
theorem isTypical_multiplicative_int : IsTypical (Multiplicative ℤ) := by
  rw [isTypical_iff_finite_or_exists_not_isOfFinOrder]
  refine Or.inr ⟨Multiplicative.ofAdd (1 : ℤ), fun h ↦ ?_⟩
  obtain ⟨k, hk_pos, hk_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hadd := congrArg Multiplicative.toAdd hk_eq
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one] at hadd
  omega

/-- Positive witness on a finite nontrivial carrier: `Multiplicative (ZMod 2)` is typical. -/
theorem isTypical_multiplicative_zmod_two : IsTypical (Multiplicative (ZMod 2)) :=
  IsTypical.of_finite

/-- Separation witness: `Multiplicative (ℕ →₀ ZMod 2)` is locally typical despite being atypical. -/
theorem isLocallyTypical_multiplicative_finsupp_zmod_two :
    IsLocallyTypical (Multiplicative (ℕ →₀ ZMod 2)) :=
  isLocallyTypical_of_commGroup _

/-- The countable direct sum `Multiplicative (ℕ →₀ ZMod 2)` is locally finite. -/
theorem isLocallyFinite_multiplicative_finsupp_zmod_two :
    TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) :=
  TauCeti.Group.isLocallyFinite_iff_isMulTorsion.mpr isMulTorsion_multiplicative_finsupp_zmod_two

end TypicalityWitnesses

/-! ### 2. Rational-logarithm and finite-subgroup logarithm sets -/

section SpectrumSets

/-- The **rational-logarithm set** $\mathbb{Q}^+_{\log} = \{\log n / m : n, m \in \mathbb{N}_{>0}\}$
with positivity guards `0 < n` and `0 < m`. -/
def ratLogSet : Set ℝ := {r : ℝ | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ r = Real.log (n : ℝ) / (m : ℝ)}

/-- Definitional expansion of `ratLogSet`. -/
theorem ratLogSet_def :
    ratLogSet = {r : ℝ | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ r = Real.log (n : ℝ) / (m : ℝ)} := by rfl

@[simp, grind =]
theorem mem_ratLogSet_iff {r : ℝ} :
    r ∈ ratLogSet ↔ ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ r = Real.log (n : ℝ) / (m : ℝ) := by rfl

/-- `0` belongs to `ratLogSet` (attained at `n = 1`, `m = 1`). -/
theorem zero_mem_ratLogSet : (0 : ℝ) ∈ ratLogSet :=
  mem_ratLogSet_iff.mpr ⟨1, 1, Nat.one_pos, Nat.one_pos, by simp⟩

/-- Every element of `ratLogSet` is nonnegative. -/
theorem nonneg_of_mem_ratLogSet {r : ℝ} (hr : r ∈ ratLogSet) : 0 ≤ r := by
  rcases mem_ratLogSet_iff.mp hr with ⟨n, m, hn, _, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_nonneg (Real.log_nonneg hn1) (Nat.cast_nonneg m)

/-- The **finite-subgroup logarithm set**
$\{\log n / |H| : H \le G\text{ finite}, n \in \mathbb{N}_{>0}\}$ of a group `G`. -/
def finiteSubgroupLogSet (G : Type*) [Group G] : Set ℝ :=
  {r : ℝ | ∃ H : Subgroup G, Finite H ∧ ∃ n : ℕ, 0 < n ∧ r = Real.log (n : ℝ) / (Nat.card H : ℝ)}

/-- Definitional expansion of `finiteSubgroupLogSet`. -/
theorem finiteSubgroupLogSet_def (G : Type*) [Group G] :
    finiteSubgroupLogSet G = {r : ℝ | ∃ H : Subgroup G, Finite H ∧ ∃ n : ℕ, 0 < n ∧
      r = Real.log (n : ℝ) / (Nat.card H : ℝ)} := by rfl

@[simp, grind =]
theorem mem_finiteSubgroupLogSet_iff {G : Type*} [Group G] {r : ℝ} :
    r ∈ finiteSubgroupLogSet G ↔ ∃ H : Subgroup G, Finite H ∧ ∃ n : ℕ, 0 < n ∧
      r = Real.log (n : ℝ) / (Nat.card H : ℝ) := by rfl

/-- `0` belongs to `finiteSubgroupLogSet G` for every group `G` (attained on `⊥` with `n = 1`). -/
theorem zero_mem_finiteSubgroupLogSet (G : Type*) [Group G] :
    (0 : ℝ) ∈ finiteSubgroupLogSet G :=
  mem_finiteSubgroupLogSet_iff.mpr ⟨⊥, inferInstance, 1, Nat.one_pos, by simp⟩

/-- Inclusion of subgroups induces monotonicity of `finiteSubgroupLogSet`. -/
theorem finiteSubgroupLogSet_mono_subgroup {G : Type*} [Group G] (K : Subgroup G) :
    finiteSubgroupLogSet K ⊆ finiteSubgroupLogSet G := by
  intro r hr
  rcases mem_finiteSubgroupLogSet_iff.mp hr with ⟨L, hfinL, n, hn, rfl⟩
  have : Finite L := hfinL
  let e : L ≃* L.map K.subtype :=
    MulEquiv.ofBijective (K.subtype.subgroupMap L)
      ⟨fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : L.map K.subtype ↦ z.1) hxy)),
        MonoidHom.subgroupMap_surjective _ _⟩
  exact mem_finiteSubgroupLogSet_iff.mpr
    ⟨L.map K.subtype, Finite.of_equiv L e.toEquiv, n, hn, by rw [Nat.card_congr e.toEquiv]⟩

private lemma finiteSubgroupLogSet_subset_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : finiteSubgroupLogSet G ⊆ finiteSubgroupLogSet H := by
  intro r hr
  rcases mem_finiteSubgroupLogSet_iff.mp hr with ⟨K, hfinK, n, hn, rfl⟩
  have : Finite K := hfinK
  let eK : K ≃* K.map e.toMonoidHom :=
    MulEquiv.ofBijective (e.toMonoidHom.subgroupMap K)
      ⟨fun x y hxy ↦ Subtype.ext (e.injective (congrArg (fun z : K.map e.toMonoidHom ↦ z.1) hxy)),
        MonoidHom.subgroupMap_surjective _ _⟩
  exact mem_finiteSubgroupLogSet_iff.mpr
    ⟨K.map e.toMonoidHom, Finite.of_equiv K eK.toEquiv, n, hn,
      by rw [Nat.card_congr eK.toEquiv]⟩

/-- `finiteSubgroupLogSet` is invariant under multiplicative group isomorphism. -/
theorem finiteSubgroupLogSet_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    finiteSubgroupLogSet G = finiteSubgroupLogSet H :=
  Subset.antisymm (finiteSubgroupLogSet_subset_of_mulEquiv e)
    (finiteSubgroupLogSet_subset_of_mulEquiv e.symm)

/-- Every element of `finiteSubgroupLogSet G` belongs to `ratLogSet`. -/
theorem finiteSubgroupLogSet_subset_ratLogSet (G : Type*) [Group G] :
    finiteSubgroupLogSet G ⊆ ratLogSet := by
  intro r hr
  rcases mem_finiteSubgroupLogSet_iff.mp hr with ⟨H, hfinH, n, hn, rfl⟩
  have : Finite H := hfinH
  exact mem_ratLogSet_iff.mpr ⟨n, Nat.card H, hn, Nat.card_pos, rfl⟩

end SpectrumSets

/-! ### 3. Finite-group SFT lemma and locally finite SFT entropy spectrum -/

section LocallyFiniteSpectrum

/-- Over a finite group `H` and a finite discrete inhabited alphabet `A`, every subshift
`Y : MulSubshift A H` is of finite type. -/
theorem isOfFiniteType_of_finite_group {A H : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] [Group H] [Finite H] (Y : MulSubshift A H) :
    Y.IsOfFiniteType := by
  classical
  let instFintypeH : Fintype H := Fintype.ofFinite H
  exact (MulSubshift.hasWindow_iff.mpr ⟨forbiddenPatterns (Y : Set (H → A)),
    fun p _ ↦ Finset.subset_univ p.support, Y.ofForbidden_forbiddenPatterns.symm⟩).isOfFiniteType

private def constSubshift (A H : Type*) [TopologicalSpace A] [T2Space A] [Group H] :
    MulSubshift A H where
  carrier := {y : H → A | ∀ h₁ h₂ : H, y h₁ = y h₂}
  isClosed := by
    have heq : {y : H → A | ∀ h₁ h₂ : H, y h₁ = y h₂} =
        ⋂ (h₁ : H) (h₂ : H), {y : H → A | y h₁ = y h₂} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact isClosed_iInter fun h₁ ↦ isClosed_iInter fun h₂ ↦
      isClosed_eq (continuous_apply h₁) (continuous_apply h₂)
  mapsTo g _ hy h₁ h₂ := hy (g * h₁) (g * h₂)

private lemma natCard_constSubshift (A H : Type*) [TopologicalSpace A] [T2Space A] [Group H] :
    Nat.card (constSubshift A H) = Nat.card A :=
  Nat.card_congr
    { toFun := fun y ↦ y.1 1
      invFun := fun a ↦ ⟨fun _ ↦ a, fun _ _ ↦ rfl⟩
      left_inv := fun y ↦ Subtype.ext (funext fun h ↦ (y.2 h 1).symm)
      right_inv := fun _ ↦ rfl }

/-- **SFT entropy spectrum of locally finite groups**: for any locally finite group `G`,
`sftEntropySet G` equals `finiteSubgroupLogSet G`. -/
theorem sftEntropySet_eq_finiteSubgroupLogSet (G : Type*) [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    sftEntropySet G = finiteSubgroupLogSet G := by
  ext r
  constructor
  · intro hr
    rw [sftEntropySet_eq_iUnion_fg G, Set.mem_iUnion] at hr
    rcases hr with ⟨F, A, tA, dA, fA, iA, Y, _, hYne, rfl⟩
    let H : Subgroup G := Subgroup.closure (F : Set G)
    have hfinH : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset F
    have : Nonempty Y := hYne.to_subtype
    exact mem_finiteSubgroupLogSet_iff.mpr
      ⟨H, hfinH, Nat.card Y, Nat.card_pos, Y.topEntropy_of_finite⟩
  · intro hr
    rcases mem_finiteSubgroupLogSet_iff.mp hr with ⟨H, hfinH, n, hn, rfl⟩
    have : Finite H := hfinH
    let instTopFin : TopologicalSpace (Fin n) := ⊥
    have : DiscreteTopology (Fin n) := ⟨rfl⟩
    let instInhFin : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
    let Y : MulSubshift (Fin n) H := constSubshift (Fin n) H
    have hYne : (Y : Set (H → Fin n)).Nonempty := ⟨fun _ ↦ ⟨0, hn⟩, fun _ _ ↦ rfl⟩
    have hYsft : Y.IsOfFiniteType := isOfFiniteType_of_finite_group Y
    have hXne : (freeExtension Y : Set (G → Fin n)).Nonempty :=
      freeExtension_nonempty_iff.mpr hYne
    refine mem_sftEntropySet_iff.mpr ⟨Fin n, instTopFin, ⟨rfl⟩, inferInstance, instInhFin,
      freeExtension Y, isOfFiniteType_freeExtension hYsft, hXne, ?_⟩
    rw [topEntropy_freeExtension hYne, Y.topEntropy_of_finite, natCard_constSubshift, Nat.card_fin]

/-- Every SFT topological entropy on a locally finite group belongs to `ratLogSet`. -/
theorem sftEntropySet_subset_ratLogSet_of_isLocallyFinite (G : Type*) [Group G]
    [TauCeti.Group.IsLocallyFinite G] :
    sftEntropySet G ⊆ ratLogSet := by
  rw [sftEntropySet_eq_finiteSubgroupLogSet G]
  exact finiteSubgroupLogSet_subset_ratLogSet G

end LocallyFiniteSpectrum

/-! ### 4. Exact SFT entropy spectrum of `Multiplicative (ℕ →₀ ZMod 2)` -/

section DirectSumSpectrum

private def prefixFinsuppSubgroup (k : ℕ) : Subgroup (Multiplicative (ℕ →₀ ZMod 2)) where
  carrier := {g | ∀ i : ℕ, k ≤ i → g.toAdd i = 0}
  mul_mem' {a b} ha hb i hi := by simp [toAdd_mul, ha i hi, hb i hi]
  one_mem' _ _ := by simp [toAdd_one]
  inv_mem' {a} ha i hi := by simp [toAdd_inv, ha i hi]

private def prefixFinsuppSubgroupEquiv (k : ℕ) :
    prefixFinsuppSubgroup k ≃ (Fin k → ZMod 2) where
  toFun x i := x.1.toAdd i.1
  invFun v :=
    ⟨Multiplicative.ofAdd (Finsupp.onFinset (Finset.range k)
        (fun i ↦ if hi : i < k then v ⟨i, hi⟩ else 0) fun i hi ↦ by
          by_cases hlt : i < k
          · exact Finset.mem_range.mpr hlt
          · simp [hlt] at hi),
      fun i hi ↦ by simp [Finsupp.onFinset_apply, not_lt.mpr hi]⟩
  left_inv x := Subtype.ext <| Multiplicative.toAdd.injective <| Finsupp.ext fun i ↦ by
    simp only [toAdd_ofAdd, Finsupp.onFinset_apply]
    by_cases hlt : i < k
    · simp [hlt]
    · simp [hlt, x.2 i (not_lt.mp hlt)]
  right_inv v := funext fun i ↦ by simp [Finsupp.onFinset_apply, i.2]

/-- Exact SFT entropy spectrum of $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$:
`sftEntropySet (Multiplicative (ℕ →₀ ZMod 2))` consists precisely of
`Real.log n / 2 ^ (m - 1)` for `0 < n` and `0 < m`. -/
theorem sftEntropySet_multiplicative_finsupp_zmod_two :
    sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) =
      {r : ℝ | ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ r = Real.log (n : ℝ) / (2 : ℝ) ^ (m - 1)} := by
  have : TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) :=
    isLocallyFinite_multiplicative_finsupp_zmod_two
  rw [sftEntropySet_eq_finiteSubgroupLogSet]
  ext r
  simp only [mem_finiteSubgroupLogSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨H, hfinH, n, hn, rfl⟩
    have : Finite H := hfinH
    have hp : IsPGroup 2 H := fun x ↦ ⟨1, Subtype.ext <| by
      simpa only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one] using
        pow_two_eq_one_multiplicative_finsupp_zmod_two x.1⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hp.exists_card_eq
    exact ⟨n, k + 1, hn, Nat.succ_pos k,
      by rw [hk, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]⟩
  · rintro ⟨n, m, hn, hm, rfl⟩
    let k : ℕ := m - 1
    have hcardH : Nat.card (prefixFinsuppSubgroup k) = 2 ^ k := by
      rw [Nat.card_congr (prefixFinsuppSubgroupEquiv k), Nat.card_fun,
        Nat.card_eq_fintype_card, ZMod.card 2, Nat.card_fin]
    exact ⟨prefixFinsuppSubgroup k, Finite.of_equiv _ (prefixFinsuppSubgroupEquiv k).symm,
      n, hn, by rw [hcardH, Nat.cast_pow, Nat.cast_ofNat]⟩

private lemma log_two_div_three_notMem_sftEntropySet_multiplicative_finsupp_zmod_two :
    Real.log 2 / 3 ∉ sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) := by
  rw [sftEntropySet_multiplicative_finsupp_zmod_two, Set.mem_ofPred_eq]
  rintro ⟨n, m, hn, _, heq⟩
  let k : ℕ := m - 1
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (2 ^ k)) = Real.log ((n : ℝ) ^ 3) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    have hmul : Real.log 2 * (2 : ℝ) ^ k = Real.log (n : ℝ) * 3 :=
      (div_eq_div_iff (by norm_num : (3 : ℝ) ≠ 0) h2k_pos.ne').mp heq
    linarith
  have hpow_real : (2 : ℝ) ^ (2 ^ k) = (n : ℝ) ^ 3 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity))
      (Set.mem_Ioi.mpr (pow_pos (Nat.cast_pos.mpr hn) 3)) hlog
  have hpow : 2 ^ (2 ^ k) = n ^ 3 := by exact_mod_cast hpow_real
  have hdvd : n ∣ 2 ^ (2 ^ k) := ⟨n ^ 2, by rw [hpow]; ring⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rw [ha, ← pow_mul] at hpow
  have hexp : 2 ^ k = a * 3 := Nat.pow_right_injective (by decide : 1 < 2) hpow
  have hdvd3 : 3 ∣ 2 ^ k := ⟨a, by omega⟩
  have hdvd2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd3
  omega

/-- Because finite subgroups of `Multiplicative (ℕ →₀ ZMod 2)` only have orders `2 ^ k`, its SFT
entropy spectrum is a strict subset of `ratLogSet` (witnessed by `Real.log 2 / 3`). -/
theorem sftEntropySet_multiplicative_finsupp_zmod_two_ssubset_ratLogSet :
    sftEntropySet (Multiplicative (ℕ →₀ ZMod 2)) ⊂ ratLogSet := by
  have : TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) :=
    isLocallyFinite_multiplicative_finsupp_zmod_two
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨sftEntropySet_subset_ratLogSet_of_isLocallyFinite _, fun heq ↦ ?_⟩
  have hmem : Real.log 2 / 3 ∈ ratLogSet :=
    mem_ratLogSet_iff.mpr ⟨2, 3, by decide, by decide, by norm_num⟩
  rw [← heq] at hmem
  exact log_two_div_three_notMem_sftEntropySet_multiplicative_finsupp_zmod_two hmem

end DirectSumSpectrum

end Papers.arxiv_2304_07582
