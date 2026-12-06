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

public import Mathlib.Data.List.TFAE
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2304_07582.GoldenMeanShift
public import Papers.arxiv_2304_07582.GrigorchukTorsion
public import Papers.arxiv_2304_07582.LocallyFiniteMME
public import TauCeti.GroupTheory.Amenable.Basic

import Mathlib.Algebra.Group.ULift
import Papers.arxiv_2304_07582.EvenShift
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.Subgroup

/-!
# Entropic Characterizations of Locally Finite Countable Amenable Groups

This module formalizes the entropic characterizations of locally finite groups among countable
amenable groups from Raymond's *Shifts of Finite Type on Locally Finite Groups*
(`main.tex`, `arXiv:2304.07582`) under standard Lean axioms,
completing Theorem II, the negative witness for local typicality on Grigorchuk's
first group, the affirmative answer to Barbieri's Question 3.19, and the Section 5 reduction of
removing local typicality from Theorem II(d).

## Main declarations

* `Papers.arxiv_2304_07582.isAtypical_grigorchukGroup`,
  `Papers.arxiv_2304_07582.not_isTypical_grigorchukGroup`,
  `Papers.arxiv_2304_07582.not_isLocallyTypical_grigorchukGroup`, and
  `Papers.arxiv_2304_07582.hasFoelnerSets_of_isLocallyFinite`: atypicality and
  non-local-typicality of `GrigorchukGroup` under standard Lean axioms, and counting-measure Følner
  sets for locally finite groups.
* `Papers.arxiv_2304_07582.eq_singleton_fixed_of_topEntropy_eq_zero`,
  `exists_isOfFiniteType_topEntropy_eq_zero_one_lt_enatCard_of_not_isLocallyFinite`,
  and `Papers.arxiv_2304_07582.exists_isOfFiniteType_topEntropy_eq_zero_one_lt_natCard_of_fg`:
  Section 4.2.1 zero-entropy SFT characterization of locally finite groups (Lemmas 4.12--4.13).
* `Papers.arxiv_2304_07582.isEntropyMinimal_of_isLocallyFinite` and
  `Papers.arxiv_2304_07582.exists_isOfFiniteType_not_isEntropyMinimal_of_not_isLocallyFinite`:
  Section 4.2.2 entropy-minimality characterization of locally finite groups (Lemmas 4.14--4.15).
* `exists_isOfFiniteType_two_isMeasureOfMaximalEntropy_of_not_isLocallyFinite`:
  Section 4.2.4 converse (Lemma 4.21) constructing two distinct measures of maximal entropy on a
  `Bool`-SFT over any non-locally-finite group (paired with `LocallyFiniteMME.lean`).
* `Papers.arxiv_2304_07582.isLocallyFinite_tfae_entropy` and
  `Papers.arxiv_2304_07582.isLocallyFinite_tfae_entropy_of_amenable`: universe-polymorphic five-way
  `List.TFAE` characterization across `(G : Type u)` and `(A : Type v)` (Theorem II).
* `Papers.arxiv_2304_07582.exists_sft_no_zero_entropy_subSFT_of_isLocallyFinite`,
  `Papers.arxiv_2304_07582.exists_countable_amenable_sft_no_zero_entropy_subSFT`,
  `Papers.arxiv_2304_07582.isLocallyFinite_of_sftEntropySet_subset_ratLogSet_of_forall_fg_torsion`,
  `Papers.arxiv_2304_07582.theoremII_witness_multiplicative_finsupp_zmod_two`, and
  `Papers.arxiv_2304_07582.theoremII_witness_not_locallyFinite_multiplicative_int`: Barbieri's
  Question 3.19, the Section 5 torsion-subgroup reduction, and intended-domain witnesses.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 1, Theorem II (lines 62--74) and Section 4.2 (lines 936--950):
    `hasFoelnerSets_of_isLocallyFinite`, `isLocallyFinite_tfae_entropy`,
    `isLocallyFinite_tfae_entropy_of_amenable`.
  - Section 1, lines 78--83 and Section 5 (Final Remarks, lines 1123--1124, Barbieri Question 3.19):
    `exists_sft_no_zero_entropy_subSFT_of_isLocallyFinite`,
    `exists_countable_amenable_sft_no_zero_entropy_subSFT`.
  - Section 2.1 (Definitions and Notation, line 109) and Section 4.2.3 (lines 1047--1056):
    `isAtypical_grigorchukGroup`, `not_isTypical_grigorchukGroup`,
    `not_isLocallyTypical_grigorchukGroup`.
  - Section 4.2.1, Lemmas 4.12--4.13 (lines 952--976): `eq_singleton_fixed_of_topEntropy_eq_zero`,
    `exists_isOfFiniteType_topEntropy_eq_zero_one_lt_enatCard_of_not_isLocallyFinite`,
    `exists_isOfFiniteType_topEntropy_eq_zero_one_lt_natCard_of_fg`.
  - Section 4.2.2, Lemmas 4.14--4.15 (lines 978--999): `isEntropyMinimal_of_isLocallyFinite`,
    `exists_isOfFiniteType_not_isEntropyMinimal_of_not_isLocallyFinite`.
  - Section 4.2.4, Lemma 4.21 (Theorem II(e) => II(a), lines 1110--1119):
    `exists_isOfFiniteType_two_isMeasureOfMaximalEntropy_of_not_isLocallyFinite`.
  - Section 5 (Final Remarks, lines 1130--1138):
    `isLocallyFinite_of_sftEntropySet_subset_ratLogSet_of_forall_fg_torsion`.

## Formalization notes

* **Nonemptiness of SFTs in MME existence** (`main.tex` lines 72, 265, 380, 946, 1085): Line 265
  explicitly allows $G$-shifts defined by forbidden patterns (and hence $G$-SFTs) to be empty, while
  lines 72, 380, 946, and 1085 assert existence of a unique Borel probability measure of maximal
  entropy for every $G$-SFT without restricting to nonempty $G$-SFTs (unlike Theorem II(b) at line
  66 and Definition 2.15 at line 318). Because `(⊥ : MulSubshift Bool G)` is of
  finite type yet supports no probability measure (`not_exists_isMeasureOfMaximalEntropy_bot` in
  `LocallyFiniteMME.lean`), condition (e) in `isLocallyFinite_tfae_entropy` and
  `isLocallyFinite_tfae_entropy_of_amenable` includes `(X : Set (G → A)).Nonempty`.
-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics FullShift Filter MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

/-! ### 1. Grigorchuk witness for `IsLocallyTypical` and Følner sets of locally finite groups -/

section GrigorchukAndFoelner

/-- Grigorchuk's first group is atypical: it is both a torsion group and infinite. -/
theorem isAtypical_grigorchukGroup : IsAtypical GrigorchukGroup :=
  isAtypical_iff.mpr ⟨isMulTorsion_grigorchukGroup, inferInstance⟩

/-- Grigorchuk's first group is not typical. -/
theorem not_isTypical_grigorchukGroup : ¬ IsTypical GrigorchukGroup := fun h ↦
  isTypical_iff.mp h (isAtypical_iff.mp isAtypical_grigorchukGroup)

/-- Grigorchuk's first group is not locally typical, providing a negative witness under standard
Lean axioms for `IsLocallyTypical` on a countable finitely generated torsion group. -/
theorem not_isLocallyTypical_grigorchukGroup : ¬ IsLocallyTypical GrigorchukGroup := by
  intro hloc
  have hfg : Group.FG (⊤ : Subgroup GrigorchukGroup) :=
    Group.fg_of_surjective (f := Subgroup.topEquiv.symm.toMonoidHom)
      (by simpa using Subgroup.topEquiv.symm.surjective)
  have htyp : IsTypical (⊤ : Subgroup GrigorchukGroup) :=
    isLocallyTypical_iff_forall_fg.mp hloc ⊤ hfg
  have hinf : Infinite (⊤ : Subgroup GrigorchukGroup) :=
    Infinite.of_injective Subgroup.topEquiv.symm Subgroup.topEquiv.symm.injective
  exact isTypical_iff.mp htyp ⟨isMulTorsion_grigorchukGroup.subgroup ⊤, hinf⟩

/-- Every locally finite group admits counting-measure Følner sets: for any finite test set
`K : Finset G`, the finite subgroup `Subgroup.closure (K : Set G)` is invariant under left
multiplication by every `g ∈ K`, so its symmetric difference `(g • F) ∆ F` has cardinality `0`. -/
theorem hasFoelnerSets_of_isLocallyFinite (G : Type*) [Group G]
    [TauCeti.Group.IsLocallyFinite G] : TauCeti.HasFoelnerSets G := by
  classical
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  let H : Subgroup G := Subgroup.closure (K : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset K
  have hHfin : (H : Set G).Finite := Set.toFinite (H : Set G)
  let F : Finset G := hHfin.toFinset
  have hne : F.Nonempty := ⟨1, hHfin.mem_toFinset.mpr H.one_mem⟩
  refine ⟨F, hne, fun g hg ↦ ?_⟩
  have hgH : g ∈ H := Subgroup.subset_closure (Finset.mem_coe.mpr hg)
  have hsmul : g • F = F := by
    ext x
    simp only [F, Finset.mem_smul_finset, smul_eq_mul, Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ H.mul_mem hgH hy,
      fun hx ↦ ⟨g⁻¹ * x, H.mul_mem (H.inv_mem hgH) hx, mul_inv_cancel_left g x⟩⟩
  rw [hsmul, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero]
  exact mul_pos hε (Nat.cast_pos.mpr hne.card_pos)

end GrigorchukAndFoelner

/-! ### 2. Private alphabet-transport helpers along bijections between discrete alphabets -/

section AlphabetTransport

private def mapAlphabetPattern {A₁ A₂ G : Type*} [Inhabited A₁] [Inhabited A₂]
    (eA : A₁ ≃ A₂) (p : Pattern A₁ G) : Pattern A₂ G where
  config g := by classical exact if g ∈ p.support then eA (p.config g) else default
  support := p.support
  condition g hg := by classical exact ite_eq_right hg

private lemma mapAlphabetPattern_mulOccursInAt_iff {A₁ A₂ G : Type*} [Inhabited A₁] [Inhabited A₂]
    [Monoid G] (eA : A₁ ≃ A₂) (p : Pattern A₁ G) (y : G → A₂) (g : G) :
    (mapAlphabetPattern eA p).mulOccursInAt y g ↔
      p.mulOccursInAt (fun k ↦ eA.symm (y k)) g := by
  classical
  rw [Pattern.mulOccursInAt_iff, Pattern.mulOccursInAt_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have h1 := h u hu; simp only [mapAlphabetPattern, hu, ↓reduceIte] at h1
    exact eA.symm_apply_eq.mpr h1
  · have hu' : u ∈ p.support := hu; simp only [mapAlphabetPattern, hu', ↓reduceIte]
    exact (eA.eq_symm_apply.mp (h u hu').symm).symm

private def mapAlphabetSubshift {A₁ A₂ G : Type*} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [Monoid G]
    (eA : A₁ ≃ A₂) (X : MulSubshift A₁ G) : MulSubshift A₂ G where
  carrier := {y : G → A₂ | (fun g ↦ eA.symm (y g)) ∈ X}
  isClosed := X.isClosed.preimage
    (continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g))
  mapsTo g _ hy := X.mapsTo g hy

private lemma mem_mapAlphabetSubshift_of_mem {A₁ A₂ G : Type*} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [Monoid G]
    (eA : A₁ ≃ A₂) {X : MulSubshift A₁ G} {x : G → A₁} (hx : x ∈ X) :
    (fun g ↦ eA (x g)) ∈ mapAlphabetSubshift eA X := by
  change (fun g ↦ eA.symm (eA (x g))) ∈ X; simpa using hx

private lemma isOfFiniteType_mapAlphabetSubshift {A₁ A₂ G : Type*}
    [TopologicalSpace A₁] [DiscreteTopology A₁] [Inhabited A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [Inhabited A₂] [Group G]
    (eA : A₁ ≃ A₂) {X : MulSubshift A₁ G} (hX : X.IsOfFiniteType) :
    (mapAlphabetSubshift eA X).IsOfFiniteType := by
  classical
  rcases hX with ⟨F, rfl⟩
  refine ⟨F.image (mapAlphabetPattern eA), ?_⟩
  ext y
  change (fun g ↦ eA.symm (y g)) ∈ MulSubshift.ofForbidden (↑F : Set (Pattern A₁ G)) ↔
    y ∈ MulSubshift.ofForbidden (↑(F.image (mapAlphabetPattern eA)) : Set (Pattern A₂ G))
  simp only [MulSubshift.mem_ofForbidden_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun hy p hp g ↦ (mapAlphabetPattern_mulOccursInAt_iff eA p y g).not.mpr (hy p hp g),
    fun hy p hp g ↦ (mapAlphabetPattern_mulOccursInAt_iff eA p y g).not.mp (hy p hp g)⟩

private lemma topEntropy_mapAlphabetSubshift {A₁ A₂ G : Type*} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [Monoid G]
    (eA : A₁ ≃ A₂) (X : MulSubshift A₁ G) :
    (mapAlphabetSubshift eA X).topEntropy = X.topEntropy :=
  (MulSubshift.topEntropy_eq_of_mulEquiv_equiv (MulEquiv.refl G) eA fun x ↦ by
    change x ∈ X ↔ (fun g ↦ eA.symm (eA (x g))) ∈ X; simp).symm

end AlphabetTransport

/-! ### 3. Section 4.2.1: Zero-entropy subshifts of finite type -/

section ZeroEntropySFT

/-- **Lemma 4.12 (Theorem II(a) => II(b), `main.tex` lines 955--964)**: over a locally finite group
`G` and finite discrete inhabited alphabet `A`, every nonempty subshift of finite type
`X : MulSubshift A G` with `X.topEntropy = 0` consists of a single shift-fixed configuration. -/
theorem eq_singleton_fixed_of_topEntropy_eq_zero {A G : Type*}
    [Group G] [TauCeti.Group.IsLocallyFinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A G} (hXsft : X.IsOfFiniteType) (hXne : (X : Set (G → A)).Nonempty)
    (hzero : X.topEntropy = 0) :
    ∃ x : G → A, (∀ g : G, mulShift g x = x) ∧ (X : Set (G → A)) = {x} := by
  obtain ⟨F, Y, _, hXY⟩ := exists_finset_freeExtension hXsft
  let H : Subgroup G := Subgroup.closure (F : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset F
  have hYne : (Y : Set (H → A)).Nonempty := freeExtension_nonempty_iff.mp (hXY ▸ hXne)
  have _ : Nonempty Y := hYne.to_subtype
  have hent : Real.log (Nat.card Y : ℝ) / (Nat.card H : ℝ) = 0 := by
    rw [← Y.topEntropy_of_finite, ← topEntropy_freeExtension hYne, ← hXY, hzero]
  have hHpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hlog : Real.log (Nat.card Y : ℝ) = 0 := (div_eq_zero_iff.mp hent).resolve_right hHpos.ne'
  have hYpos : (1 : ℝ) ≤ (Nat.card Y : ℝ) := Nat.one_le_cast.mpr Nat.card_pos
  have hcardY_real : (Nat.card Y : ℝ) = 1 := by
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1 <;> [linarith; exact h1; linarith]
  have hcardY : Nat.card Y = 1 := Nat.cast_eq_one.mp hcardY_real
  let _ : Fintype Y := Fintype.ofFinite Y
  have _ : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.mp (by
    rw [← Nat.card_eq_fintype_card]; exact hcardY.le)
  have _ : Subsingleton (freeExtension Y) :=
    (freeExtensionEquivPi H Y).symm.injective.subsingleton
  have _ : Subsingleton X := hXY.symm ▸ inferInstance
  obtain ⟨x, hx⟩ := hXne
  have hXeq : (X : Set (G → A)) = {x} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : X) ⟨x, hx⟩)⟩
  refine ⟨x, fun g ↦ ?_, hXeq⟩
  have hgx : mulShift g x ∈ (X : Set (G → A)) := X.mapsTo g hx
  rwa [hXeq, Set.mem_singleton_iff] at hgx

private lemma exists_twoPoint_freeExtension_of_not_isLocallyFinite {G : Type*} [Group G]
    (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (fun _ : G ↦ false) ∈ X ∧ (fun _ : G ↦ true) ∈ X ∧
        X.IsOfFiniteType ∧ X.topEntropy = 0 := by
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hG; push Not at hG
  obtain ⟨H, hFG, hInf⟩ := hG
  have _ : Group.FG H := hFG; have _ : Infinite H := hInf
  let X : MulSubshift Bool G := freeExtension (twoPointSubshift H)
  have hx0 : (fun _ : G ↦ false) ∈ X :=
    mem_freeExtension_iff.mpr fun _ ↦ mem_twoPointSubshift_iff.mpr (Or.inl rfl)
  have hx1 : (fun _ : G ↦ true) ∈ X :=
    mem_freeExtension_iff.mpr fun _ ↦ mem_twoPointSubshift_iff.mpr (Or.inr rfl)
  have _ : Finite (twoPointSubshift H) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_twoPointSubshift]; decide)
  have hYent : (twoPointSubshift H).topEntropy = 0 :=
    (twoPointSubshift H).topEntropy_eq_zero_of_finite_of_infinite (Set.toFinite _)
  have hXent : X.topEntropy = 0 :=
    (topEntropy_freeExtension (twoPointSubshift_nonempty H)).trans hYent
  exact ⟨X, hx0, hx1, isOfFiniteType_freeExtension (twoPointSubshift_isOfFiniteType (H := H)),
    hXent⟩

/-- **Lemma 4.13 (Theorem II(b) => II(a), `main.tex` lines 967--976)**: over any group `G` that is
not locally finite, there exists a nonempty `Bool`-subshift of finite type `X` with
`X.topEntropy = 0` containing at least two distinct configurations (`Nontrivial X` and
`1 < ENat.card X`, avoiding `Nat.card` totalization to `0` when `H ≤ G` has infinite index). -/
theorem exists_isOfFiniteType_topEntropy_eq_zero_one_lt_enatCard_of_not_isLocallyFinite
    {G : Type*} [Group G] (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsOfFiniteType ∧
        X.topEntropy = 0 ∧ Nontrivial X ∧ 1 < ENat.card X := by
  obtain ⟨X, hx0, hx1, hXsft, hXent⟩ := exists_twoPoint_freeExtension_of_not_isLocallyFinite hG
  have hnt : Nontrivial X :=
    ⟨⟨fun _ ↦ false, hx0⟩, ⟨fun _ ↦ true, hx1⟩, fun h ↦
      Bool.false_ne_true (congrFun (congrArg Subtype.val h) 1)⟩
  exact ⟨X, ⟨fun _ ↦ false, hx0⟩, hXsft, hXent, hnt,
    (ENat.one_lt_card_iff_nontrivial X).mpr hnt⟩

/-- Over any finitely generated group `G` that is not locally finite, `twoPointSubshift G` is a
nonempty `Bool`-subshift of finite type with `topEntropy = 0` and finite cardinality
`Nat.card (twoPointSubshift G) = 2 > 1`. -/
theorem exists_isOfFiniteType_topEntropy_eq_zero_one_lt_natCard_of_fg {G : Type*} [Group G]
    [Group.FG G] (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsOfFiniteType ∧
        X.topEntropy = 0 ∧ 1 < Nat.card X := by
  have _ : Infinite G := not_finite_iff_infinite.mp fun hfin ↦
    hG (@TauCeti.Group.IsLocallyFinite.of_finite G _ hfin)
  have _ : Finite (twoPointSubshift G) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_twoPointSubshift]; decide)
  exact ⟨twoPointSubshift G, twoPointSubshift_nonempty G, twoPointSubshift_isOfFiniteType,
    (twoPointSubshift G).topEntropy_eq_zero_of_finite_of_infinite (Set.toFinite _),
    by rw [natCard_twoPointSubshift]; decide⟩

end ZeroEntropySFT

/-! ### 4. Section 4.2.2: Entropy minimality of subshifts of finite type -/

section EntropyMinimality

private lemma exists_freeExtension_of_hasWindow_subset {A G : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    {H : Subgroup G} {W : Finset G} (hWH : (W : Set G) ⊆ H)
    {Z : MulSubshift A G} (hZW : Z.HasWindow W) :
    ∃ Z_H : MulSubshift A H, Z = freeExtension Z_H := by
  classical
  rcases MulSubshift.hasWindow_iff.mp hZW with ⟨F, hFW, rfl⟩
  let pull : Pattern A G → Pattern A H := fun p ↦
    { config := fun h ↦ p.config h.1
      support := p.support.preimage Subtype.val Subtype.val_injective.injOn
      condition := fun h hh ↦ p.condition h.1 fun hmem ↦ hh (Finset.mem_preimage.mpr hmem) }
  have hmap : ∀ {p : Pattern A G}, p ∈ F → mapSubgroupPattern H (pull p) = p := fun {p} hp ↦ by
    have hpH : (p.support : Set G) ⊆ H := (Finset.coe_subset.mpr (hFW p hp)).trans hWH
    refine Pattern.ext_of_support ?_ fun g hg ↦ ?_
    · ext g
      simp only [mapSubgroupPattern_support, pull, Finset.mem_map, Finset.mem_preimage,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h, hh, hhg⟩ ↦ hhg ▸ hh, fun hg' ↦ ⟨⟨g, hpH hg'⟩, hg', rfl⟩⟩
    · have hgP : g ∈ p.support := by
        rw [mapSubgroupPattern_support] at hg
        rcases Finset.mem_map.mp hg with ⟨h, hh, rfl⟩
        dsimp only [pull] at hh
        exact Finset.mem_preimage.mp hh
      exact mapSubgroupPattern_config_coe H (pull p) ⟨g, hpH hgP⟩
  refine ⟨MulSubshift.ofForbidden (pull '' F), ?_⟩
  rw [freeExtension_ofForbidden]; symm; congr 1; ext p; simp only [Set.mem_image]
  refine ⟨?_, fun hp ↦ ⟨pull p, ⟨p, hp, rfl⟩, hmap hp⟩⟩
  rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hmap hq]

/-- **Lemma 4.14 (Theorem II(a) => II(c), `main.tex` lines 981--991)**: over a locally finite group
`G` and finite discrete inhabited alphabet `A`, every subshift of finite type `X : MulSubshift A G`
is entropy minimal. -/
theorem isEntropyMinimal_of_isLocallyFinite {A G : Type*}
    [Group G] [TauCeti.Group.IsLocallyFinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    X.IsEntropyMinimal := by
  classical
  rw [MulSubshift.isEntropyMinimal_iff_isSFTEntropyMinimal hX, MulSubshift.isSFTEntropyMinimal_iff]
  intro Y hYsft hYne hYlt
  obtain ⟨W₁, hW₁⟩ := hX.exists_hasWindow
  obtain ⟨W₂, hW₂⟩ := hYsft.exists_hasWindow
  let W : Finset G := W₁ ∪ W₂
  let H : Subgroup G := Subgroup.closure (W : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset W
  have hWH : (W : Set G) ⊆ H := Subgroup.subset_closure
  obtain ⟨X_H, hXH⟩ := exists_freeExtension_of_hasWindow_subset hWH
    (hW₁.mono Finset.subset_union_left)
  obtain ⟨Y_H, hYH⟩ := exists_freeExtension_of_hasWindow_subset hWH
    (hW₂.mono Finset.subset_union_right)
  have hYHlt : Y_H < X_H := by
    have hlt_ext : freeExtension Y_H < freeExtension X_H := hYH ▸ hXH ▸ hYlt
    exact lt_of_le_of_ne (freeExtension_le_iff.mp hlt_ext.le)
      fun heq ↦ hlt_ext.ne (freeExtension_eq_iff.mpr heq)
  have hYH_ne : (Y_H : Set (H → A)).Nonempty :=
    freeExtension_nonempty_iff.mp (hYH ▸ hYne)
  have hXH_ne : (X_H : Set (H → A)).Nonempty := hYH_ne.mono hYHlt.le
  have _ : Nonempty Y_H := hYH_ne.to_subtype
  have hcard_lt : Nat.card Y_H < Nat.card X_H := by
    change Nat.card (Y_H : Set (H → A)) < Nat.card (X_H : Set (H → A))
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hYHlt) (Set.toFinite _)
  have hHpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  calc Y.topEntropy
      = Y_H.topEntropy := by rw [hYH, topEntropy_freeExtension hYH_ne]
    _ = Real.log (Nat.card Y_H : ℝ) / (Nat.card H : ℝ) := Y_H.topEntropy_of_finite
    _ < Real.log (Nat.card X_H : ℝ) / (Nat.card H : ℝ) :=
        div_lt_div_of_pos_right
          (Real.log_lt_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_lt.mpr hcard_lt)) hHpos
    _ = X_H.topEntropy := X_H.topEntropy_of_finite.symm
    _ = X.topEntropy := by rw [hXH, topEntropy_freeExtension hXH_ne]

private lemma exists_not_isEntropyMinimal_of_equiv_bool {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (eA : Bool ≃ A) (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift A G,
      (X : Set (G → A)).Nonempty ∧ X.IsOfFiniteType ∧ ¬ X.IsEntropyMinimal := by
  obtain ⟨X₀, hx0, hx1, hX₀sft, hX₀ent⟩ := exists_twoPoint_freeExtension_of_not_isLocallyFinite hG
  let X : MulSubshift A G := mapAlphabetSubshift eA X₀
  let c₀ : G → A := fun _ ↦ eA false
  have hc₀ : c₀ ∈ X := mem_mapAlphabetSubshift_of_mem eA hx0
  have hc₁ : (fun _ : G ↦ eA true) ∈ X := mem_mapAlphabetSubshift_of_mem eA hx1
  let Z : MulSubshift A G :=
    { carrier := {c₀}
      isClosed := isClosed_singleton
      mapsTo := fun _ _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl }
  have hZlt : Z < X := lt_of_le_of_ne (fun _ hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hc₀) fun heq ↦ by
    have hmem : (fun _ : G ↦ eA true) ∈ (Z : Set (G → A)) := heq ▸ hc₁
    exact Bool.false_ne_true (eA.injective (congrFun (Set.mem_singleton_iff.mp hmem).symm 1))
  have hZent : Z.topEntropy = 0 := Z.topEntropy_singleton_eq_zero rfl
  have hXent : X.topEntropy = 0 := (topEntropy_mapAlphabetSubshift eA X₀).trans hX₀ent
  refine ⟨X, ⟨c₀, hc₀⟩, isOfFiniteType_mapAlphabetSubshift eA hX₀sft, fun hmin ↦ ?_⟩
  linarith [MulSubshift.isEntropyMinimal_iff.mp hmin Z ⟨c₀, rfl⟩ hZlt]

/-- **Lemma 4.15 (Theorem II(c) => II(a), `main.tex` lines 994--999)**: over any group `G` that is
not locally finite, there exists a nonempty `Bool`-subshift of finite type that is not entropy
minimal. -/
theorem exists_isOfFiniteType_not_isEntropyMinimal_of_not_isLocallyFinite {G : Type*} [Group G]
    (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsOfFiniteType ∧ ¬ X.IsEntropyMinimal :=
  exists_not_isEntropyMinimal_of_equiv_bool (Equiv.refl Bool) hG

end EntropyMinimality

/-! ### 5. Section 4.2.4 converse: Multiple measures of maximal entropy on non-locally-finite groups
-/

section MultipleMeasuresOfMaximalEntropy

private lemma exists_two_isMeasureOfMaximalEntropy_of_equiv_bool {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [MeasurableSpace A] [BorelSpace A] (eA : Bool ≃ A)
    (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift A G,
      (X : Set (G → A)).Nonempty ∧ X.IsOfFiniteType ∧
        ∃ μ₁ μ₂ : Measure X,
          μ₁ ≠ μ₂ ∧ X.IsMeasureOfMaximalEntropy μ₁ ∧ X.IsMeasureOfMaximalEntropy μ₂ := by
  obtain ⟨X₀, hx0, hx1, hX₀sft, hX₀ent⟩ := exists_twoPoint_freeExtension_of_not_isLocallyFinite hG
  let X : MulSubshift A G := mapAlphabetSubshift eA X₀
  have hy0 : (fun _ : G ↦ eA false) ∈ X := mem_mapAlphabetSubshift_of_mem eA hx0
  have hy1 : (fun _ : G ↦ eA true) ∈ X := mem_mapAlphabetSubshift_of_mem eA hx1
  have hXsft : X.IsOfFiniteType := isOfFiniteType_mapAlphabetSubshift eA hX₀sft
  have hXent : X.topEntropy = 0 := (topEntropy_mapAlphabetSubshift eA X₀).trans hX₀ent
  let x₀ : X := ⟨fun _ ↦ eA false, hy0⟩
  let x₁ : X := ⟨fun _ ↦ eA true, hy1⟩
  have hfix₀ : ∀ g : G, X.restrictShift g x₀ = x₀ :=
    fun g ↦ Subtype.ext (by rw [MulSubshift.coe_restrictShift]; rfl)
  have hfix₁ : ∀ g : G, X.restrictShift g x₁ = x₁ :=
    fun g ↦ Subtype.ext (by rw [MulSubshift.coe_restrictShift]; rfl)
  have hmme₀ : X.IsMeasureOfMaximalEntropy (Measure.dirac x₀) :=
    MulSubshift.isMeasureOfMaximalEntropy_of_topEntropy_eq_zero
      (isMulShiftInvariantMeasure_dirac_of_fixed hfix₀) hXent
  have hmme₁ : X.IsMeasureOfMaximalEntropy (Measure.dirac x₁) :=
    MulSubshift.isMeasureOfMaximalEntropy_of_topEntropy_eq_zero
      (isMulShiftInvariantMeasure_dirac_of_fixed hfix₁) hXent
  let S : Set X := {x : X | x.1 1 = eA false}
  have hS : MeasurableSet S :=
    (measurableSet_singleton (eA false)).preimage
      ((measurable_pi_apply (1 : G)).comp measurable_subtype_coe)
  have hne : (Measure.dirac x₀ : Measure X) ≠ Measure.dirac x₁ := fun heq ↦ by
    have hval := congrArg (fun ν : Measure X ↦ ν S) heq
    have hx₀S : x₀ ∈ S := rfl
    have hx₁S : x₁ ∉ S := fun h ↦ Bool.false_ne_true (eA.injective h.symm)
    rw [Measure.dirac_apply' x₀ hS, Set.indicator_of_mem hx₀S, Pi.one_apply,
      Measure.dirac_apply' x₁ hS, Set.indicator_of_notMem hx₁S] at hval
    exact one_ne_zero hval
  exact ⟨X, ⟨fun _ ↦ eA false, hy0⟩, hXsft, Measure.dirac x₀, Measure.dirac x₁, hne, hmme₀, hmme₁⟩

/-- **Lemma 4.21 (Theorem II(e) => II(a), `main.tex` lines 1112--1119)**: over any group `G` that is
not locally finite, there exists a nonempty `Bool`-subshift of finite type admitting at least two
distinct measures of maximal entropy. -/
theorem exists_isOfFiniteType_two_isMeasureOfMaximalEntropy_of_not_isLocallyFinite {G : Type*}
    [Group G] (hG : ¬ TauCeti.Group.IsLocallyFinite G) :
    ∃ X : MulSubshift Bool G,
      (X : Set (G → Bool)).Nonempty ∧ X.IsOfFiniteType ∧
        ∃ μ₁ μ₂ : Measure X,
          μ₁ ≠ μ₂ ∧ X.IsMeasureOfMaximalEntropy μ₁ ∧ X.IsMeasureOfMaximalEntropy μ₂ :=
  exists_two_isMeasureOfMaximalEntropy_of_equiv_bool (Equiv.refl Bool) hG

end MultipleMeasuresOfMaximalEntropy

/-! ### 6. Theorem II: Five-way entropic characterization of locally finite countable amenable
groups -/

section TheoremII

private lemma topEntropy_twoPointSubshift_of_hasFoelnerSets {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) (H : Subgroup G) [Infinite H] :
    (twoPointSubshift H).topEntropy = 0 := by
  let _ : TopologicalSpace G := ⊥; have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have _ : DiscreteTopology H :=
    DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
  have _ : TauCeti.Amenable G := TauCeti.Amenable.of_hasFoelnerSets hG
  have _ : TauCeti.Amenable H := TauCeti.Amenable.subgroup H; have _ : Countable H := inferInstance
  obtain ⟨F, hF⟩ :=
    (hasFoelnerSets_iff_exists_isRightFoelnerSeq (G := H)).mp TauCeti.Amenable.hasFoelnerSets
  have htend := (twoPointSubshift H).tendsto_topEntropy_of_isRightFoelnerSeq hF
  have hcard : ∀ n : ℕ,
      Real.log (Nat.card (admissibleBlocks (twoPointSubshift H : Set (H → Bool)) (F n))) /
        ((F n).card : ℝ) = Real.log 2 / ((F n).card : ℝ) := fun n ↦ by
    rw [admissibleBlocks_twoPointSubshift_card (hF.nonempty n), Nat.cast_ofNat]
  simp_rw [hcard] at htend
  have hzero : Tendsto (fun n : ℕ ↦ Real.log 2 / ((F n).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp hF.tendsto_card_atTop_of_infinite)
  exact tendsto_nhds_unique htend hzero

/-- **Theorem II (`main.tex` lines 62--74 & 936--948)** in terms of
`TauCeti.HasFoelnerSets G`: for a countable group `G : Type u` admitting counting-measure Følner
sets and any alphabet universe `v`, local finiteness of `G` is equivalent to each of:
1. every nonempty zero-entropy `G`-SFT over a finite discrete inhabited alphabet `A : Type v` being
   a shift-fixed singleton;
2. every `G`-SFT over a finite discrete inhabited alphabet `A : Type v` being entropy minimal;
3. local typicality of `G` together with `sftEntropySet G = finiteSubgroupLogSet G ⊆ ratLogSet`;
4. existence and uniqueness of a measure of maximal entropy on every nonempty `G`-SFT over a finite
   discrete inhabited Borel alphabet `A : Type v`. -/
theorem isLocallyFinite_tfae_entropy.{u, v} (G : Type u) [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) :
    [TauCeti.Group.IsLocallyFinite G,
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        (X : MulSubshift A G), X.IsOfFiniteType → (X : Set (G → A)).Nonempty →
          X.topEntropy = 0 → ∃ x : G → A, (∀ g : G, mulShift g x = x) ∧ (X : Set (G → A)) = {x},
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        (X : MulSubshift A G), X.IsOfFiniteType → X.IsEntropyMinimal,
      IsLocallyTypical G ∧ sftEntropySet G = finiteSubgroupLogSet G ∧
        finiteSubgroupLogSet G ⊆ ratLogSet,
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        [MeasurableSpace A] [BorelSpace A] (X : MulSubshift A G),
        X.IsOfFiniteType → (X : Set (G → A)).Nonempty →
          ∃! μ : Measure X, X.IsMeasureOfMaximalEntropy μ].TFAE := by
  tfae_have 1 → 2 := fun hlf A _ _ _ _ X hXsft hXne hzero ↦
    @eq_singleton_fixed_of_topEntropy_eq_zero A G _ hlf _ _ _ _ X hXsft hXne hzero
  tfae_have 2 → 1 := fun h0ent ↦ by
    by_contra hnotLF
    rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hnotLF; push Not at hnotLF
    obtain ⟨H, hFG, hInf⟩ := hnotLF
    have _ : Group.FG H := hFG; have _ : Infinite H := hInf
    let X₀ : MulSubshift Bool G := freeExtension (twoPointSubshift H)
    have hx0 : (fun _ : G ↦ false) ∈ X₀ :=
      mem_freeExtension_iff.mpr fun _ ↦ mem_twoPointSubshift_iff.mpr (Or.inl rfl)
    have hx1 : (fun _ : G ↦ true) ∈ X₀ :=
      mem_freeExtension_iff.mpr fun _ ↦ mem_twoPointSubshift_iff.mpr (Or.inr rfl)
    have hX₀ent : X₀.topEntropy = 0 :=
      (topEntropy_freeExtension (twoPointSubshift_nonempty H)).trans
        (topEntropy_twoPointSubshift_of_hasFoelnerSets hG H)
    let _ : TopologicalSpace (ULift.{v} Bool) := ⊥
    have _ : DiscreteTopology (ULift.{v} Bool) := ⟨rfl⟩
    let eA : Bool ≃ ULift.{v} Bool := Equiv.ulift.symm
    let X : MulSubshift (ULift.{v} Bool) G := mapAlphabetSubshift eA X₀
    have hy0 : (fun _ : G ↦ eA false) ∈ X := mem_mapAlphabetSubshift_of_mem eA hx0
    have hy1 : (fun _ : G ↦ eA true) ∈ X := mem_mapAlphabetSubshift_of_mem eA hx1
    have hXsft : X.IsOfFiniteType := isOfFiniteType_mapAlphabetSubshift eA
      (isOfFiniteType_freeExtension (twoPointSubshift_isOfFiniteType (H := H)))
    have hXent : X.topEntropy = 0 := (topEntropy_mapAlphabetSubshift eA X₀).trans hX₀ent
    obtain ⟨x, _, hXeq⟩ := h0ent (ULift.{v} Bool) X hXsft ⟨fun _ ↦ eA false, hy0⟩ hXent
    have h0x : (fun _ : G ↦ eA false) = x := Set.mem_singleton_iff.mp (hXeq ▸ hy0)
    have h1x : (fun _ : G ↦ eA true) = x := Set.mem_singleton_iff.mp (hXeq ▸ hy1)
    exact Bool.false_ne_true (eA.injective (congrFun (h0x.trans h1x.symm) 1))
  tfae_have 1 → 3 := fun hlf A _ _ _ _ X hXsft ↦
    @isEntropyMinimal_of_isLocallyFinite A G _ hlf _ _ _ _ X hXsft
  tfae_have 3 → 1 := fun hmin ↦ by
    by_contra hnotLF
    let _ : TopologicalSpace (ULift.{v} Bool) := ⊥
    have _ : DiscreteTopology (ULift.{v} Bool) := ⟨rfl⟩
    obtain ⟨X, _, hXsft, hnotMin⟩ :=
      exists_not_isEntropyMinimal_of_equiv_bool (Equiv.ulift.symm : Bool ≃ ULift.{v} Bool) hnotLF
    exact hnotMin (hmin (ULift.{v} Bool) X hXsft)
  tfae_have 1 → 4 := fun hlf ↦
    ⟨@isLocallyTypical_of_isLocallyFinite G _ hlf, @sftEntropySet_eq_finiteSubgroupLogSet G _ hlf,
      finiteSubgroupLogSet_subset_ratLogSet G⟩
  tfae_have 4 → 1 := fun ⟨htyp, heq, hsub⟩ ↦
    isLocallyFinite_of_isLocallyTypical_of_sftEntropySet_subset_ratLogSet htyp (heq ▸ hsub)
  tfae_have 1 → 5 := fun hlf A _ _ _ _ _ _ X hXsft hXne ↦
    @existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite A G _ _ hlf _ _ _ _ _ _ X hXsft hXne
  tfae_have 5 → 1 := fun hmme ↦ by
    by_contra hnotLF
    let _ : TopologicalSpace (ULift.{v} Bool) := ⊥
    have _ : DiscreteTopology (ULift.{v} Bool) := ⟨rfl⟩
    let _ : MeasurableSpace (ULift.{v} Bool) := borel (ULift.{v} Bool)
    have _ : BorelSpace (ULift.{v} Bool) := ⟨rfl⟩
    obtain ⟨X, hXne, hXsft, μ₁, μ₂, hne, hμ₁, hμ₂⟩ :=
      exists_two_isMeasureOfMaximalEntropy_of_equiv_bool
        (Equiv.ulift.symm : Bool ≃ ULift.{v} Bool) hnotLF
    obtain ⟨μ, _, huniq⟩ := hmme (ULift.{v} Bool) X hXsft hXne
    exact hne ((huniq μ₁ hμ₁).trans (huniq μ₂ hμ₂).symm)
  tfae_finish

/-- **Theorem II (`main.tex` lines 62--74 & 936--948)** for discrete amenable
groups: for a countable discrete topological group `G : Type u` satisfying `TauCeti.Amenable G` and
any alphabet universe `v`, local finiteness of `G` is equivalent to the four entropic and
measure-theoretic conditions on `G`-SFTs. -/
theorem isLocallyFinite_tfae_entropy_of_amenable.{u, v} (G : Type u) [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [TauCeti.Amenable G] :
    [TauCeti.Group.IsLocallyFinite G,
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        (X : MulSubshift A G), X.IsOfFiniteType → (X : Set (G → A)).Nonempty →
          X.topEntropy = 0 → ∃ x : G → A, (∀ g : G, mulShift g x = x) ∧ (X : Set (G → A)) = {x},
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        (X : MulSubshift A G), X.IsOfFiniteType → X.IsEntropyMinimal,
      IsLocallyTypical G ∧ sftEntropySet G = finiteSubgroupLogSet G ∧
        finiteSubgroupLogSet G ⊆ ratLogSet,
      ∀ (A : Type v) [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
        [MeasurableSpace A] [BorelSpace A] (X : MulSubshift A G),
        X.IsOfFiniteType → (X : Set (G → A)).Nonempty →
          ∃! μ : Measure X, X.IsMeasureOfMaximalEntropy μ].TFAE :=
  isLocallyFinite_tfae_entropy.{u, v} G TauCeti.Amenable.hasFoelnerSets

end TheoremII

/-! ### 7. Barbieri's Question 3.19, Section 5 reduction, and intended-domain witnesses -/

section BarbieriReductionAndWitnesses

/-- **Affirmative construction for Barbieri's Question 3.19 (`main.tex` lines 78--83 & 1123--1124)**
on locally finite groups: over any nontrivial locally finite group `G`, there exists a nonempty
`Bool`-subshift of finite type `X` with no shift-fixed configuration, and consequently every
nonempty `G`-subshift of finite type `Y ≤ X` has strictly positive topological entropy
`0 < Y.topEntropy`. -/
theorem exists_sft_no_zero_entropy_subSFT_of_isLocallyFinite (G : Type*) [Group G] [Nontrivial G]
    [TauCeti.Group.IsLocallyFinite G] :
    ∃ X : MulSubshift Bool G,
      X.IsOfFiniteType ∧ (X : Set (G → Bool)).Nonempty ∧
        (∀ x ∈ X, ∃ g : G, mulShift g x ≠ x) ∧
        (∀ Y : MulSubshift Bool G, Y ≤ X → Y.IsOfFiniteType →
          (Y : Set (G → Bool)).Nonempty → 0 < Y.topEntropy) := by
  classical
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let H : Subgroup G := Subgroup.closure (({g₀} : Finset G) : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset {g₀}
  have hg₀H : g₀ ∈ H := Subgroup.subset_closure (Finset.mem_singleton_self g₀)
  let Y₀ : MulSubshift Bool H :=
    { carrier := {y : H → Bool | ¬ ∀ h : H, y h = y 1}
      isClosed := (Set.toFinite _).isClosed
      mapsTo := fun k y hy hall ↦ hy fun h ↦ by
        simpa only [mulShift_apply, mul_inv_cancel_left, mul_inv_cancel] using
          (hall (k⁻¹ * h)).trans (hall k⁻¹).symm }
  let y₀ : H → Bool := fun h ↦ decide (h.1 = 1)
  have hy₀_mem : y₀ ∈ Y₀ := fun hall ↦ hg₀ <| by
    simpa only [y₀, OneMemClass.coe_one, decide_true, decide_eq_true_eq] using hall ⟨g₀, hg₀H⟩
  let X : MulSubshift Bool G := freeExtension Y₀
  have hXsft : X.IsOfFiniteType := isOfFiniteType_freeExtension (isOfFiniteType_of_finite_group Y₀)
  have hXne : (X : Set (G → Bool)).Nonempty := freeExtension_nonempty_iff.mpr ⟨y₀, hy₀_mem⟩
  have hnofix : ∀ x ∈ X, ∃ g : G, mulShift g x ≠ x := fun x hx ↦ by
    by_contra hall_eq; push Not at hall_eq
    exact freeExtension_restrict_mem hx fun h ↦ by
      simpa only [mulShift_apply, mul_one, OneMemClass.coe_one] using congrFun (hall_eq h.1) 1
  refine ⟨X, hXsft, hXne, hnofix, fun Y hYX hYsft hYne ↦ ?_⟩
  by_contra hnotPos
  obtain ⟨x, hfix, hYeq⟩ := eq_singleton_fixed_of_topEntropy_eq_zero hYsft hYne
    (le_antisymm (not_lt.mp hnotPos) Y.topEntropy_nonneg)
  obtain ⟨g, hgx⟩ := hnofix x (hYX (SetLike.mem_coe.mp (hYeq ▸ Set.mem_singleton x)))
  exact hgx (hfix g)

universe u in
/-- **Affirmative answer to Barbieri's Question 3.19 (`main.tex` lines 78--83 & 1123--1124)**: in
every universe `Type u`, there exists an infinite countable discrete amenable group `G` (realized by
`ULift.{u} (Multiplicative (ℕ →₀ ZMod 2))`) and a nonempty `Bool`-subshift of finite type `X` on `G`
containing no shift-fixed configuration and no nonempty zero-entropy `G`-subshift of finite type. -/
theorem exists_countable_amenable_sft_no_zero_entropy_subSFT :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G),
      DiscreteTopology G ∧ Countable G ∧ Infinite G ∧
        TauCeti.Amenable G ∧ TauCeti.HasFoelnerSets G ∧
        ∃ X : MulSubshift Bool G,
          X.IsOfFiniteType ∧ (X : Set (G → Bool)).Nonempty ∧
            (∀ x ∈ X, ∃ g : G, mulShift g x ≠ x) ∧
            (∀ Y : MulSubshift Bool G, Y ≤ X → Y.IsOfFiniteType →
              (Y : Set (G → Bool)).Nonempty → 0 < Y.topEntropy) := by
  let G₀ := Multiplicative (ℕ →₀ ZMod 2)
  let G := ULift.{u} G₀; let e : G ≃* G₀ := MulEquiv.ulift
  let _ : TopologicalSpace G := ⊥; have hdG : DiscreteTopology G := ⟨rfl⟩
  have _ : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  have hcnt : Countable G :=
    Equiv.ulift.countable_iff.mpr (Multiplicative.toAdd.countable_iff.mpr inferInstance)
  obtain ⟨htor₀, hinf₀⟩ := isAtypical_iff.mp isAtypical_multiplicative_finsupp_zmod_two
  have hinf : Infinite G := Equiv.ulift.infinite_iff.mpr hinf₀
  have _ : Infinite G := hinf
  have htor : IsMulTorsion G := fun g ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor₀ (e g))
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, e.injective (by rw [map_pow, hpow, map_one])⟩
  have _ : TauCeti.Group.IsLocallyFinite G :=
    TauCeti.Group.isLocallyFinite_iff_isMulTorsion.mpr htor
  have hFoelner : TauCeti.HasFoelnerSets G := hasFoelnerSets_of_isLocallyFinite G
  exact ⟨G, inferInstance, ⊥, inferInstance, hdG, hcnt, hinf,
    TauCeti.Amenable.of_hasFoelnerSets hFoelner, hFoelner,
    exists_sft_no_zero_entropy_subSFT_of_isLocallyFinite G⟩

/-- **Section 5 reduction of removing local typicality (`main.tex` lines 1130--1138)**: if every
finitely generated infinite torsion group `H` admits a nonempty `H`-SFT with topological entropy
outside `ratLogSet` (`¬ sftEntropySet H ⊆ ratLogSet`), then every group `G` satisfying
`sftEntropySet G ⊆ ratLogSet` is locally finite without assuming `IsLocallyTypical G`. -/
theorem isLocallyFinite_of_sftEntropySet_subset_ratLogSet_of_forall_fg_torsion.{u}
    {G : Type u} [Group G]
    (hfg : ∀ (H : Type u) [Group H], Group.FG H → Infinite H → IsMulTorsion H →
      ¬ sftEntropySet H ⊆ ratLogSet)
    (hent : sftEntropySet G ⊆ ratLogSet) :
    TauCeti.Group.IsLocallyFinite G := by
  have htor : IsMulTorsion G := isMulTorsion_of_sftEntropySet_subset_ratLogSet hent
  by_contra hnotLF
  rw [TauCeti.Group.isLocallyFinite_iff_forall_fg] at hnotLF; push Not at hnotLF
  obtain ⟨H, hFG, hInf⟩ := hnotLF
  refine hfg H hFG hInf (htor.subgroup H) (Subset.trans (fun r hr ↦ ?_) hent)
  rcases mem_sftEntropySet_iff.mp hr with ⟨A, tA, dA, fA, iA, Y, hYsft, hYne, rfl⟩
  exact mem_sftEntropySet_iff.mpr ⟨A, tA, dA, fA, iA, freeExtension Y,
    isOfFiniteType_freeExtension hYsft, freeExtension_nonempty_iff.mpr hYne,
    topEntropy_freeExtension hYne⟩

/-- Positive intended-domain witness on `Multiplicative (ℕ →₀ ZMod 2)`: it is countable, infinite,
locally finite (`isLocallyFinite_multiplicative_finsupp_zmod_two`), and admits counting-measure
Følner sets, so all five equivalent conditions of `isLocallyFinite_tfae_entropy` hold on
`Multiplicative (ℕ →₀ ZMod 2)`. -/
theorem theoremII_witness_multiplicative_finsupp_zmod_two :
    Countable (Multiplicative (ℕ →₀ ZMod 2)) ∧
      TauCeti.HasFoelnerSets (Multiplicative (ℕ →₀ ZMod 2)) ∧
      Infinite (Multiplicative (ℕ →₀ ZMod 2)) ∧
      TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) ∧
      (∀ X : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2)),
        X.IsOfFiniteType → X.IsEntropyMinimal) ∧
      (∀ X : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2)),
        X.IsOfFiniteType → (X : Set (Multiplicative (ℕ →₀ ZMod 2) → Bool)).Nonempty →
          ∃! μ : Measure X, X.IsMeasureOfMaximalEntropy μ) := by
  let G := Multiplicative (ℕ →₀ ZMod 2)
  have hcnt : Countable G := Multiplicative.toAdd.countable_iff.mpr inferInstance
  have hlf : TauCeti.Group.IsLocallyFinite G := isLocallyFinite_multiplicative_finsupp_zmod_two
  have _ : TauCeti.Group.IsLocallyFinite G := hlf
  have hFoelner : TauCeti.HasFoelnerSets G := hasFoelnerSets_of_isLocallyFinite G
  have htfae := isLocallyFinite_tfae_entropy.{0, 0} G hFoelner
  have hmin := (htfae.out 1 3).mp hlf; have hmme := (htfae.out 1 5).mp hlf
  exact ⟨hcnt, hFoelner, isAtypical_multiplicative_finsupp_zmod_two.infinite, hlf,
    fun X hX ↦ hmin Bool X hX, fun X hXsft hXne ↦ hmme Bool X hXsft hXne⟩

/-- Negative intended-domain witness on `Multiplicative ℤ`: it is countable and admits
counting-measure Følner sets (`TauCeti.hasFoelnerSets_multiplicative_int`), yet is not locally
finite, so all four entropic characterizations in `isLocallyFinite_tfae_entropy` fail on
`Multiplicative ℤ`. -/
theorem theoremII_witness_not_locallyFinite_multiplicative_int :
    Countable (Multiplicative ℤ) ∧
      TauCeti.HasFoelnerSets (Multiplicative ℤ) ∧
      ¬ TauCeti.Group.IsLocallyFinite (Multiplicative ℤ) ∧
      (∃ X : MulSubshift Bool (Multiplicative ℤ),
        (X : Set (Multiplicative ℤ → Bool)).Nonempty ∧ X.IsOfFiniteType ∧ ¬ X.IsEntropyMinimal) ∧
      ¬ (IsLocallyTypical (Multiplicative ℤ) ∧
          sftEntropySet (Multiplicative ℤ) = finiteSubgroupLogSet (Multiplicative ℤ) ∧
          finiteSubgroupLogSet (Multiplicative ℤ) ⊆ ratLogSet) := by
  let G := Multiplicative ℤ
  have hcnt : Countable G := Multiplicative.toAdd.countable_iff.mpr inferInstance
  have hFoelner : TauCeti.HasFoelnerSets G := TauCeti.hasFoelnerSets_multiplicative_int
  have hinf : Infinite G := Multiplicative.toAdd.infinite_iff.mpr inferInstance
  have hnotLF : ¬ TauCeti.Group.IsLocallyFinite G := fun hlf ↦ by
    have _ : TauCeti.Group.IsLocallyFinite G := hlf
    exact isTypical_iff.mp isTypical_multiplicative_int
      ⟨TauCeti.Group.IsLocallyFinite.isMulTorsion, hinf⟩
  have htfae := isLocallyFinite_tfae_entropy.{0, 0} G hFoelner
  exact ⟨hcnt, hFoelner, hnotLF,
    exists_isOfFiniteType_not_isEntropyMinimal_of_not_isLocallyFinite hnotLF,
    mt (htfae.out 4 1).mp hnotLF⟩

end BarbieriReductionAndWitnesses

end Papers.arxiv_2304_07582
