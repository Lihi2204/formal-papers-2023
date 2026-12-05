module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iosif Petrakis, "Topologies of open complemented subsets", arXiv:2312.17095 (v1),
https://arxiv.org/abs/2312.17095. Original paper copyright (c) 2023 Iosif Petrakis, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_17095.BaseTopologyDefs

import Mathlib.Tactic.Linarith

/-!
# Canonical `cs`-Topologies Induced by Bases and Moduli of Openness

Formalization of the second half of Section 9 (lines 3955–4013) of Iosif Petrakis, "Topologies of
open complemented subsets" (`arXiv:2312.17095v1`), under standard Lean axioms: relative bases on
`↥A` (`CSBase.restrict`, `CSBSpace.restrict`) and ambient restrictions (`CSBase.relBaseColl`,
`CSBase.relβX`, `CSBase.relβEmpty`, `CSBase.relβInter`); canonical `𝒯_ℬ`-openness
(`CSBase.IsOpen`, `CSBase.openColl`), moduli (`CSBase.OpenMod`, `CSBase.openModSet`,
`CSBase.isOpen_iff_nonempty_openMod`), covering moduli (`CSBase.OpenMod.IsCovering`), and the
metric-base bridge (`CSBase.ofMetric_isOpen_iff`, `CSBase.OpenMod.equivMetricBaseModulus`);
induced `CSTopology` (`CSBase.toCSTopology`, `CSBSpace.toCSSpace`), Myhill's unique choice
principle (`CSBase.OpenMod.myhillUnion`), and bundled modulus pairs `CSBOpenModPair`.

## Source correspondence & errata

* `main.tex`, Section 9 (`\label{sec: csbtop}`, lines 3955–4013):
  line 3955, `\label{rem: baserel}`, `\label{def: canonicalcs}`, and `\label{prp: cstopb}`.
* Errata: (1) Line 3955: `IsCoveringInter` can fail on `CSBase.restrict` without `1`-tightness
  (`not_isCoveringInter_restrict_bool`, vs `CSBase.isCovering_restrict_of_isOneTight`); (2)
  `\label{rem: baserel}`: line 3963 writes `\beta_{\emptyset_X}(a)` for `\beta_{\emptyset_X}(u)`,
  and line 3964 depends on the ambient representative on `ℝ`
  (`not_wellDefined_relRestrict_βInter_real`); (3) `\label{prp: cstopb}`(iv) (line 3998): `op_B`
  is not covering when `B¹ = ∅` and `B⁰ ≠ X` (`not_isCovering_ofBase_empty_bool`, vs
  `CSBase.OpenMod.isCovering_ofBase_iff` and `CSBase.IsCoveringInter.isCovering_ofBase`).
-/

public section

namespace Papers.arxiv_2312_17095
open scoped Papers.arxiv_2312_17095
universe u v

attribute [local instance 100] metricIneq isExtIneq_metricIneq isTightIneq_metricIneq
  isApartness_metricIneq isSymmIneq_metricIneq isCotransIneq_metricIneq

/-! ### Relative bases on subtypes and ambient restrictions -/

namespace CSBase
section RelativeBase
variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- Carrier `{A.incl⁻¹(B) | B ∈ ℬ}` of basic complemented subsets on the subtype `↥A`. -/
def restrictCarrier (ℬ : CSBase X) (A : ExtSubset X) : ExtSubset (CompSubset ↥A) :=
  CompSubset.collOfPred fun H ↦
    ∃ B ∈ ℬ.carrier, CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B = H
theorem restrictCarrier_def (ℬ : CSBase X) (A : ExtSubset X) (H : CompSubset ↥A) :
    H ∈ ℬ.restrictCarrier A ↔
      ∃ B ∈ ℬ.carrier, CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B = H := by rfl
@[simp, grind =] theorem mem_restrictCarrier_iff {ℬ : CSBase X} {A : ExtSubset X}
    {H : CompSubset ↥A} : H ∈ ℬ.restrictCarrier A ↔
      ∃ B ∈ ℬ.carrier, CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B = H := by rfl
theorem preimage_incl_mem_restrictCarrier (ℬ : CSBase X) (A : ExtSubset X) {B : CompSubset X}
    (hB : B ∈ ℬ.carrier) :
    CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B ∈ ℬ.restrictCarrier A :=
  ⟨B, hB, rfl⟩

omit [IsExtIneq X] in
theorem mem_pos_of_preimage_incl_eq {A : ExtSubset X} {B : CompSubset X} {H : CompSubset ↥A}
    (h : CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B = H) {z : ↥A}
    (hz : z ∈ H.pos) : z.1 ∈ B.pos := by
  rw [← h, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff] at hz; exact hz

private noncomputable def restrictWitness {ℬ : CSBase X} {A : ExtSubset X}
    (H : ↥(ℬ.restrictCarrier A)) : ↥ℬ.carrier :=
  ⟨Classical.choose H.2, (Classical.choose_spec H.2).1⟩
private lemma restrictWitness_preimage {ℬ : CSBase X} {A : ExtSubset X}
    (H : ↥(ℬ.restrictCarrier A)) :
    CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 (restrictWitness H).1 = H.1 :=
  (Classical.choose_spec H.2).2
private lemma mem_pos_restrictWitness {ℬ : CSBase X} {A : ExtSubset X}
    (H : ↥(ℬ.restrictCarrier A)) {z : ↥A} (hz : z ∈ H.1.pos) : z.1 ∈ (restrictWitness H).1.pos :=
  mem_pos_of_preimage_incl_eq (restrictWitness_preimage H) hz

/-- Relative `CSBase ↥A` induced on `↥A` by pulling `ℬ` back along `A.incl`. -/
noncomputable def restrict (ℬ : CSBase X) (A : ExtSubset X) : CSBase ↥A where
  carrier := ℬ.restrictCarrier A
  βX a := ⟨CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 (ℬ.βX a.1).1,
    ℬ.preimage_incl_mem_restrictCarrier A (ℬ.βX_mem a.1)⟩
  βX_congr {_ _} h := Subtype.ext <|
    congrArg (fun B : ↥ℬ.carrier ↦ CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B.1)
      (ℬ.βX_congr h)
  βEmpty u := ⟨CompSubset.preimage A.incl A.isStronglyExtensional_incl.1
      (ℬ.βEmpty ⟨u.1.1, u.2⟩).1,
    ℬ.preimage_incl_mem_restrictCarrier A (ℬ.βEmpty_mem ⟨u.1.1, u.2⟩)⟩
  βInter H₁ H₂ z :=
    let B₁ := restrictWitness H₁; let B₂ := restrictWitness H₂
    let zX : ↥(B₁.1.pos.inter B₂.1.pos) :=
      ⟨z.1.1, mem_pos_restrictWitness H₁ z.2.1, mem_pos_restrictWitness H₂ z.2.2⟩
    ⟨CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 (ℬ.βInter B₁ B₂ zX).1,
      ℬ.preimage_incl_mem_restrictCarrier A (ℬ.βInter_mem B₁ B₂ zX)⟩
  βInter_congr H₁ H₂ {_ _} h := Subtype.ext <|
    congrArg (fun B : ↥ℬ.carrier ↦ CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B.1)
      (ℬ.βInter_congr (restrictWitness H₁) (restrictWitness H₂) h)
  mem_pos_βX a := ExtSubset.mem_preimage_iff.mpr (ℬ.mem_pos_βX a.1)
  mem_pos_βEmpty u := ExtSubset.mem_preimage_iff.mpr (ℬ.mem_pos_βEmpty ⟨u.1.1, u.2⟩)
  βEmpty_le u := (CompSubset.preimage_mono A.isStronglyExtensional_incl.1
    (ℬ.βEmpty_le ⟨u.1.1, u.2⟩)).trans
      (CompSubset.preimage_botSubset A.incl A.isStronglyExtensional_incl.1).le
  mem_pos_βInter H₁ H₂ z := ExtSubset.mem_preimage_iff.mpr <|
    ℬ.mem_pos_βInter (restrictWitness H₁) (restrictWitness H₂)
      ⟨z.1.1, mem_pos_restrictWitness H₁ z.2.1, mem_pos_restrictWitness H₂ z.2.2⟩
  βInter_le H₁ H₂ z := by
    have hle := CompSubset.preimage_mono A.isStronglyExtensional_incl.1 <|
      ℬ.βInter_le (restrictWitness H₁) (restrictWitness H₂)
        ⟨z.1.1, mem_pos_restrictWitness H₁ z.2.1, mem_pos_restrictWitness H₂ z.2.2⟩
    rwa [CompSubset.preimage_inter, restrictWitness_preimage H₁,
      restrictWitness_preimage H₂] at hle
@[simp, grind =] theorem carrier_restrict (ℬ : CSBase X) (A : ExtSubset X) :
    (ℬ.restrict A).carrier = ℬ.restrictCarrier A := by rfl
@[simp, grind =] theorem val_restrict_βX (ℬ : CSBase X) (A : ExtSubset X) (a : ↥A) :
    ((ℬ.restrict A).βX a).1 =
      CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 (ℬ.βX a.1).1 := by rfl
@[simp, grind =] theorem val_restrict_βEmpty (ℬ : CSBase X) (A : ExtSubset X)
    (u : ↥(ExtSubset.extEmpty ↥A)) : ((ℬ.restrict A).βEmpty u).1 =
      CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 (ℬ.βEmpty ⟨u.1.1, u.2⟩).1 :=
  by rfl
theorem exists_witness_restrict_βInter (ℬ : CSBase X) (A : ExtSubset X)
    (H₁ H₂ : ↥(ℬ.restrict A).carrier) :
    ∃ (B₁ B₂ : ↥ℬ.carrier)
      (h₁ : CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B₁.1 = H₁.1)
      (h₂ : CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B₂.1 = H₂.1),
      ∀ z : ↥(H₁.1.pos.inter H₂.1.pos), ((ℬ.restrict A).βInter H₁ H₂ z).1 =
        CompSubset.preimage A.incl A.isStronglyExtensional_incl.1
          (ℬ.βInter B₁ B₂ ⟨z.1.1, mem_pos_of_preimage_incl_eq h₁ z.2.1,
            mem_pos_of_preimage_incl_eq h₂ z.2.2⟩).1 :=
  ⟨restrictWitness H₁, restrictWitness H₂, restrictWitness_preimage H₁,
    restrictWitness_preimage H₂, fun _ ↦ rfl⟩

theorem isCoveringTop_restrict (ℬ : CSBase X) (A : ExtSubset X) :
    (ℬ.restrict A).IsCoveringTop := (ℬ.restrict A).isCoveringTop
theorem isCoveringBot_restrict (ℬ : CSBase X) (A : ExtSubset X) :
    (ℬ.restrict A).IsCoveringBot := (ℬ.restrict A).isCoveringBot
/-- If every basic subset in `ℬ` is `1`-tight on `A`, then `ℬ.restrict A` is covering. -/
theorem isCovering_restrict_of_isOneTight_on (ℬ : CSBase X) (A : ExtSubset X)
    (ht : ∀ B ∈ ℬ.carrier, ∀ a ∈ A, a ∉ B.pos → a ∈ B.neg) : (ℬ.restrict A).IsCovering := by
  refine (ℬ.restrict A).isCovering_of_forall_isOneTight ?_
  rw [carrier_restrict]; rintro H ⟨B, hB, rfl⟩ a ha
  exact ExtSubset.mem_preimage_iff.mpr
    (ht B hB a.1 a.2 fun hp ↦ ha (ExtSubset.mem_preimage_iff.mpr hp))
theorem isCovering_restrict_of_isOneTight (ℬ : CSBase X) (A : ExtSubset X)
    (ht : ∀ B ∈ ℬ.carrier, B.IsOneTight) : (ℬ.restrict A).IsCovering :=
  ℬ.isCovering_restrict_of_isOneTight_on A fun B hB a _ ↦ ht B hB a
/-- If `ℬ.IsCoveringInter` holds and all pairwise positive intersections of basic subsets lie in
`A`, then `ℬ.restrict A` inherits `IsCoveringInter`. -/
theorem IsCoveringInter.restrict_of_inter_pos_le {ℬ : CSBase X} (hcov : ℬ.IsCoveringInter)
    (A : ExtSubset X) (hsub : ∀ B C : ↥ℬ.carrier, B.1.pos.inter C.1.pos ≤ A) :
    (ℬ.restrict A).IsCoveringInter := by
  rw [isCoveringInter_iff_iInter_neg_le]; intro H₁ H₂ a ha
  rcases ℬ.exists_witness_restrict_βInter A H₁ H₂ with ⟨B₁, B₂, h₁, h₂, hβ⟩
  have haX : a.1 ∈ B₁.1.neg.union B₂.1.neg :=
    (ℬ.isCoveringInter_iff_iInter_neg_le.mp hcov B₁ B₂)
      (ExtSubset.mem_iInter_iff.mpr fun z ↦ by
        let zA : ↥A := ⟨z.1, hsub B₁ B₂ z.2⟩
        have hz₁ : zA ∈ H₁.1.pos := by
          rw [← h₁, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]; exact z.2.1
        have hz₂ : zA ∈ H₂.1.pos := by
          rw [← h₂, CompSubset.pos_preimage, ExtSubset.mem_preimage_iff]; exact z.2.2
        have hm := ExtSubset.mem_iInter_iff.mp ha ⟨zA, hz₁, hz₂⟩
        rwa [hβ ⟨zA, hz₁, hz₂⟩, CompSubset.neg_preimage, ExtSubset.mem_preimage_iff] at hm)
  rw [← h₁, ← h₂, ExtSubset.mem_union_iff, CompSubset.neg_preimage, CompSubset.neg_preimage,
    ExtSubset.mem_preimage_iff, ExtSubset.mem_preimage_iff]; exact haX

/-- Ambient relative base collection `ℬ_A := {0_{B_A} ∪ (B_A ∩ B) | B ∈ ℬ}` in `CompSubset X`. -/
def relBaseColl (ℬ : CSBase X) (A : ExtSubset X) : ExtSubset (CompSubset X) :=
  CompSubset.collOfPred fun K ↦ ∃ B ∈ ℬ.carrier, K = CompSubset.relRestrict A B
theorem relBaseColl_def (ℬ : CSBase X) (A : ExtSubset X) (K : CompSubset X) :
    K ∈ ℬ.relBaseColl A ↔ ∃ B ∈ ℬ.carrier, K = CompSubset.relRestrict A B := by rfl
@[simp, grind =] theorem mem_relBaseColl_iff {ℬ : CSBase X} {A : ExtSubset X} {K : CompSubset X} :
    K ∈ ℬ.relBaseColl A ↔ ∃ B ∈ ℬ.carrier, K = CompSubset.relRestrict A B := by rfl
theorem relRestrict_mem_relBaseColl (ℬ : CSBase X) (A : ExtSubset X) {B : CompSubset X}
    (hB : B ∈ ℬ.carrier) : CompSubset.relRestrict A B ∈ ℬ.relBaseColl A := ⟨B, hB, rfl⟩
/-- Order isomorphism identifying `↥(ℬ.restrictCarrier A)` with `↥(ℬ.relBaseColl A)`. -/
def restrictCarrierOrderIsoRelBaseColl (ℬ : CSBase X) (A : ExtSubset X) :
    ↥(ℬ.restrictCarrier A) ≃o ↥(ℬ.relBaseColl A) :=
  let hse := A.isStronglyExtensional_incl.1; let hstr := A.isStronglyExtensional_incl.2
  { toFun := fun H ↦ ⟨CompSubset.image A.incl hstr.1 H.1, by
      rcases H.2 with ⟨B, hB, hBH⟩
      exact ⟨B, hB, hBH ▸ (CompSubset.relRestrict_eq_image_preimage_incl A B).symm⟩⟩
    invFun := fun K ↦ ⟨CompSubset.preimage A.incl hse K.1, by
      rcases K.2 with ⟨B, hB, hKB⟩; refine ⟨B, hB, ?_⟩
      rw [hKB, CompSubset.relRestrict_eq_image_preimage_incl, CompSubset.preimage_image hse hstr]⟩
    left_inv := fun H ↦ Subtype.ext (CompSubset.preimage_image hse hstr H.1)
    right_inv := fun K ↦ by
      apply Subtype.ext; rcases K.2 with ⟨B, _, hKB⟩
      change CompSubset.image A.incl hstr.1 (CompSubset.preimage A.incl hse K.1) = K.1
      rw [hKB, CompSubset.relRestrict_eq_image_preimage_incl, CompSubset.preimage_image hse hstr]
    map_rel_iff' := @fun H₁ H₂ ↦
      ⟨fun h ↦ (CompSubset.preimage_image hse hstr H₁.1).symm.le.trans <|
         (CompSubset.preimage_mono hse h).trans (CompSubset.preimage_image hse hstr H₂.1).le,
       fun h ↦ CompSubset.image_mono hstr.1 h⟩ }

section AmbientModuli
variable (ℬ : CSBase X) (A : ExtSubset X)

/-- Ambient relative top base-modulus `β_A(a) := 0_{B_A} ∪ (B_A ∩ β_X(a))` for `a : ↥A`. -/
def relβX (a : ↥A) : ↥(ℬ.relBaseColl A) :=
  ⟨CompSubset.relRestrict A (ℬ.βX a.1).1, ℬ.relRestrict_mem_relBaseColl A (ℬ.βX_mem a.1)⟩
theorem relβX_def (a : ↥A) : (ℬ.relβX A a).1 = CompSubset.relRestrict A (ℬ.βX a.1).1 := by rfl
@[simp, grind =] theorem val_relβX_apply (a : ↥A) :
    (ℬ.relβX A a).1 = CompSubset.relRestrict A (ℬ.βX a.1).1 := by rfl
theorem relβX_spec (a : ↥A) :
    a.1 ∈ (ℬ.relβX A a).1.pos ∧ (ℬ.relβX A a).1 ≤ CompSubset.ofPos A := by
  simp only [val_relβX_apply, CompSubset.le_iff, CompSubset.pos_relRestrict,
    CompSubset.neg_relRestrict, CompSubset.pos_ofPos, CompSubset.neg_ofPos]
  exact ⟨⟨a.2, ℬ.mem_pos_βX a.1⟩, fun _ h ↦ h.1, ExtSubset.extEmpty_le _⟩

/-- Ambient relative bottom base-modulus `β_{∅_A}(u) := 0_{B_A} ∪ (B_A ∩ β_{∅_X}(u))`. -/
def relβEmpty (u : ↥(ExtSubset.extEmpty ↥A)) : ↥(ℬ.relBaseColl A) :=
  ⟨CompSubset.relRestrict A (ℬ.βEmpty ⟨u.1.1, u.2⟩).1,
    ℬ.relRestrict_mem_relBaseColl A (ℬ.βEmpty_mem ⟨u.1.1, u.2⟩)⟩
theorem relβEmpty_def (u : ↥(ExtSubset.extEmpty ↥A)) :
    (ℬ.relβEmpty A u).1 = CompSubset.relRestrict A (ℬ.βEmpty ⟨u.1.1, u.2⟩).1 := by rfl
@[simp, grind =] theorem val_relβEmpty_apply (u : ↥(ExtSubset.extEmpty ↥A)) :
    (ℬ.relβEmpty A u).1 = CompSubset.relRestrict A (ℬ.βEmpty ⟨u.1.1, u.2⟩).1 := by rfl
theorem relβEmpty_spec (u : ↥(ExtSubset.extEmpty ↥A)) :
    u.1.1 ∈ (ℬ.relβEmpty A u).1.pos ∧
      (ℬ.relβEmpty A u).1 ≤ ⟨ExtSubset.extEmpty X, A, ExtSubset.extEmpty_disj A⟩ := by
  simp only [val_relβEmpty_apply, CompSubset.le_iff, CompSubset.pos_relRestrict,
    CompSubset.neg_relRestrict]
  exact ⟨⟨u.1.2, ℬ.mem_pos_βEmpty ⟨u.1.1, u.2⟩⟩, fun _ h ↦ (ℬ.βEmpty_le ⟨u.1.1, u.2⟩).1 h.2,
    fun x hxA ↦ ⟨hxA, (ℬ.βEmpty_le ⟨u.1.1, u.2⟩).2 (ExtSubset.mem_univ x)⟩⟩

/-- Ambient relative intersection modulus `a ↦ 0_{B_A} ∪ (B_A ∩ β_{B, C}(a))` for `B, C ∈ ℬ`. -/
def relβInter (B C : ↥ℬ.carrier) (a : ↥(A.inter (B.1.pos.inter C.1.pos))) :
    ↥(ℬ.relBaseColl A) :=
  ⟨CompSubset.relRestrict A (ℬ.βInter B C ⟨a.1, a.2.2⟩).1,
    ℬ.relRestrict_mem_relBaseColl A (ℬ.βInter_mem B C ⟨a.1, a.2.2⟩)⟩
theorem relβInter_def (B C : ↥ℬ.carrier) (a : ↥(A.inter (B.1.pos.inter C.1.pos))) :
    (ℬ.relβInter A B C a).1 = CompSubset.relRestrict A (ℬ.βInter B C ⟨a.1, a.2.2⟩).1 := by rfl
@[simp, grind =] theorem val_relβInter_apply (B C : ↥ℬ.carrier)
    (a : ↥(A.inter (B.1.pos.inter C.1.pos))) :
    (ℬ.relβInter A B C a).1 = CompSubset.relRestrict A (ℬ.βInter B C ⟨a.1, a.2.2⟩).1 := by rfl
theorem relβInter_spec (B C : ↥ℬ.carrier) (a : ↥(A.inter (B.1.pos.inter C.1.pos))) :
    a.1 ∈ (ℬ.relβInter A B C a).1.pos ∧
      (ℬ.relβInter A B C a).1 ≤
        (CompSubset.relRestrict A B.1).inter (CompSubset.relRestrict A C.1) := by
  simp only [val_relβInter_apply, CompSubset.le_iff, CompSubset.pos_relRestrict,
    CompSubset.neg_relRestrict, CompSubset.pos_inter, CompSubset.neg_inter]
  refine ⟨⟨a.2.1, ℬ.mem_pos_βInter B C ⟨a.1, a.2.2⟩⟩,
    fun x hx ↦ let hp := (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).1 hx.2; ⟨⟨hx.1, hp.1⟩, ⟨hx.1, hp.2⟩⟩, ?_⟩
  rintro x (⟨hxA, hxB⟩ | ⟨hxA, hxC⟩)
  · exact ⟨hxA, (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).2 (Or.inl hxB)⟩
  · exact ⟨hxA, (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).2 (Or.inr hxC)⟩

/-- Ambient top covering identity `(A, ∅_X) = 0_{(A, ∅_X)} ∪ ⋃_{a ∈ A} relβX A a`. -/
theorem ofPos_eq_zeroOf_union_iUnion_relβX : CompSubset.ofPos A =
    (CompSubset.ofPos A).zeroOf.union (CompSubset.iUnion fun a : ↥A ↦ (ℬ.relβX A a).1) := by
  apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
  · simp only [CompSubset.pos_ofPos, CompSubset.pos_union, CompSubset.pos_zeroOf,
      CompSubset.pos_iUnion, val_relβX_apply, CompSubset.pos_relRestrict,
      ExtSubset.mem_union_iff, ExtSubset.notMem_extEmpty, false_or, ExtSubset.mem_iUnion_iff,
      ExtSubset.mem_inter_iff]
    exact ⟨fun hxA ↦ ⟨⟨x, hxA⟩, hxA, ℬ.mem_pos_βX x⟩, fun ⟨_, hxA, _⟩ ↦ hxA⟩
  · simp only [CompSubset.neg_ofPos, CompSubset.neg_union, CompSubset.neg_zeroOf,
      CompSubset.mem_dom_iff, CompSubset.pos_ofPos, CompSubset.neg_iUnion, val_relβX_apply,
      CompSubset.neg_relRestrict, ExtSubset.notMem_extEmpty, or_false, ExtSubset.mem_inter_iff,
      ExtSubset.mem_iInter_iff, false_iff, not_and]
    intro hxA h
    exact Ineq.irrefl x (((ℬ.βX x).1).disj x (ℬ.mem_pos_βX x) x (h ⟨x, hxA⟩).2)
/-- Ambient bottom covering identity `(∅_X, A) = 0_{(A, ∅_X)} ∪ ⋃_{u ∈ ∅_A} relβEmpty A u`. -/
theorem botOfPos_eq_zeroOf_union_iUnion_relβEmpty :
    (⟨ExtSubset.extEmpty X, A, ExtSubset.extEmpty_disj A⟩ : CompSubset X) =
      (CompSubset.ofPos A).zeroOf.union
        (CompSubset.iUnion fun u : ↥(ExtSubset.extEmpty ↥A) ↦ (ℬ.relβEmpty A u).1) := by
  apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x <;> simp [CompSubset.mem_dom_iff]
end AmbientModuli

/-- Ambient intersection covering identity under `ℬ.IsCoveringInter` and `B¹ ∩ C¹ ≤ A`. -/
theorem IsCoveringInter.relRestrict_inter_eq {ℬ : CSBase X} (hcov : ℬ.IsCoveringInter)
    (A : ExtSubset X) (B C : ↥ℬ.carrier) (hsub : B.1.pos.inter C.1.pos ≤ A) :
    (CompSubset.relRestrict A B.1).inter (CompSubset.relRestrict A C.1) =
      (CompSubset.ofPos A).zeroOf.union
        (CompSubset.iUnion fun a : ↥(A.inter (B.1.pos.inter C.1.pos)) ↦
          (ℬ.relβInter A B C a).1) := by
  apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
  · simp only [CompSubset.pos_inter, CompSubset.pos_relRestrict, CompSubset.pos_union,
      CompSubset.pos_zeroOf, CompSubset.pos_iUnion, val_relβInter_apply, ExtSubset.mem_inter_iff,
      ExtSubset.mem_union_iff, ExtSubset.notMem_extEmpty, false_or, ExtSubset.mem_iUnion_iff]
    exact ⟨fun ⟨⟨hxA, hxB⟩, _, hxC⟩ ↦
        ⟨⟨x, hxA, hxB, hxC⟩, hxA, ℬ.mem_pos_βInter B C ⟨x, hxB, hxC⟩⟩,
      fun ⟨a, hx⟩ ↦ let hp := (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).1 hx.2; ⟨⟨hx.1, hp.1⟩, hx.1, hp.2⟩⟩
  · simp only [CompSubset.neg_inter, CompSubset.neg_relRestrict, CompSubset.neg_union,
      CompSubset.neg_zeroOf, CompSubset.mem_dom_iff, CompSubset.pos_ofPos, CompSubset.neg_ofPos,
      CompSubset.neg_iUnion, val_relβInter_apply, ExtSubset.mem_union_iff,
      ExtSubset.mem_inter_iff, ExtSubset.notMem_extEmpty, or_false, ExtSubset.mem_iInter_iff]
    refine ⟨fun hx ↦ hx.elim
        (fun ⟨hxA, hxB⟩ ↦ ⟨hxA, fun a ↦ ⟨hxA, (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).2 (Or.inl hxB)⟩⟩)
        (fun ⟨hxA, hxC⟩ ↦ ⟨hxA, fun a ↦ ⟨hxA, (ℬ.βInter_le B C ⟨a.1, a.2.2⟩).2 (Or.inr hxC)⟩⟩),
      fun ⟨hxA, h⟩ ↦ ((ℬ.isCoveringInter_iff_iInter_neg_le.mp hcov B C)
        (ExtSubset.mem_iInter_iff.mpr fun z ↦ (h ⟨z.1, hsub z.2, z.2⟩).2)).imp
          (And.intro hxA) (And.intro hxA)⟩
end RelativeBase
end CSBase

/-- Bundled relative `CSBSpace` on `↥A` induced by restricting `X.base` to `A`. -/
@[reducible] noncomputable def CSBSpace.restrict (X : CSBSpace.{u}) (A : ExtSubset X.carrier) :
    CSBSpace.{u} := CSBSpace.of (↥A) (X.base.restrict A)

/-! ### Canonical `cs`-topology induced by a base and moduli of openness -/

namespace CSBase
section CanonicalOpenAndModuli
variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- A complemented subset `G` is `𝒯_ℬ`-open if every `x ∈ G¹` admits `B ∈ ℬ` with `x ∈ B¹` and
`B ≤ G`. -/
def IsOpen (ℬ : CSBase X) (G : CompSubset X) : Prop :=
  ∀ x ∈ G.pos, ∃ B ∈ ℬ.carrier, x ∈ B.pos ∧ B ≤ G
theorem isOpen_def (ℬ : CSBase X) (G : CompSubset X) :
    ℬ.IsOpen G ↔ ∀ x ∈ G.pos, ∃ B ∈ ℬ.carrier, x ∈ B.pos ∧ B ≤ G := by rfl
@[grind =] theorem isOpen_iff {ℬ : CSBase X} {G : CompSubset X} :
    ℬ.IsOpen G ↔ ∀ x ∈ G.pos, ∃ B ∈ ℬ.carrier, x ∈ B.pos ∧ B ≤ G := by rfl
theorem isOpen_iff_canonPoint [IsSymmIneq X] (ℬ : CSBase X) (G : CompSubset X) :
    ℬ.IsOpen G ↔ ∀ x : X, CompSubset.canonPoint x ≤ G →
      ∃ B ∈ ℬ.carrier, CompSubset.canonPoint x ≤ B ∧ B ≤ G := by
  simp only [isOpen_def, CompSubset.canonPoint_le_iff]
theorem isOpen_iff_canonPointIn [IsSymmIneq X] (ℬ : CSBase X) (G : CompSubset X) :
    ℬ.IsOpen G ↔ ∀ p ∈ CompSubset.CanonPointIn G, ∃ B ∈ ℬ.carrier, p.PointMem B ∧ B ≤ G := by
  rw [isOpen_def]; refine ⟨fun hG p ⟨x, hxG, hp⟩ ↦ ?_, fun hG x hxG ↦ ?_⟩
  · rcases hG x hxG with ⟨B, hB, hxB, hBG⟩
    exact ⟨B, hB, hp ▸ CompSubset.canonPoint_le_iff.mpr hxB, hBG⟩
  · rcases hG (CompSubset.canonPoint x) ⟨x, hxG, rfl⟩ with ⟨B, hB, hpB, hBG⟩
    exact ⟨B, hB, CompSubset.canonPoint_le_iff.mp hpB, hBG⟩
theorem isExtProp_isOpen (ℬ : CSBase X) : IsExtProp ℬ.IsOpen := by
  intro G H hGH hG; rw [CompSubset.equiv_iff_eq] at hGH; exact hGH ▸ hG

/-- Collection `𝒯_ℬ := {G ∈ E^Disj(X) | T_ℬ(G)}` of `𝒯_ℬ`-open complemented subsets. -/
def openColl (ℬ : CSBase X) : ExtSubset (CompSubset X) :=
  ExtSubset.ofPred ℬ.IsOpen ℬ.isExtProp_isOpen
theorem openColl_def (ℬ : CSBase X) (G : CompSubset X) : G ∈ ℬ.openColl ↔ ℬ.IsOpen G := by rfl
@[simp, grind =] theorem mem_openColl_iff {ℬ : CSBase X} {G : CompSubset X} :
    G ∈ ℬ.openColl ↔ ℬ.IsOpen G := by rfl

/-- Bundled modulus of openness `op_G : G¹ → ℬ` for `G` with respect to `ℬ : CSBase X`. -/
structure OpenMod (ℬ : CSBase X) (G : CompSubset X) where
  /-- Underlying assignment `G¹ → ℬ` of basic complemented subsets. -/
  toFun : ↥G.pos → ↥ℬ.carrier
  /-- Extensionality (`SetoidFun` condition): equivalent points map to the same basic subset. -/
  map_equiv' : ∀ ⦃x x' : ↥G.pos⦄, x.1 ≈ x'.1 → toFun x = toFun x'
  /-- Membership condition `x ∈ (op_G(x))¹` for every `x ∈ G¹`. -/
  mem_pos' : ∀ x : ↥G.pos, x.1 ∈ (toFun x).1.pos
  /-- Inclusion condition `op_G(x) ≤ G` for every `x ∈ G¹`. -/
  base_le' : ∀ x : ↥G.pos, (toFun x).1 ≤ G

namespace OpenMod
section Basic
variable {ℬ : CSBase X} {G : CompSubset X}
/-- `FunLike` coercion from `ℬ.OpenMod G` to `↥G.pos → ↥ℬ.carrier`. -/
instance instFunLike : FunLike (ℬ.OpenMod G) ↥G.pos ↥ℬ.carrier where
  coe := OpenMod.toFun
  coe_injective op₁ op₂ h := by cases op₁; cases op₂; cases h; rfl
@[simp, grind =] theorem coe_mk (f : ↥G.pos → ↥ℬ.carrier)
    (hm : ∀ ⦃x x' : ↥G.pos⦄, x.1 ≈ x'.1 → f x = f x') (hp : ∀ x : ↥G.pos, x.1 ∈ (f x).1.pos)
    (hb : ∀ x : ↥G.pos, (f x).1 ≤ G) (x : ↥G.pos) :
    (OpenMod.mk f hm hp hb : ℬ.OpenMod G) x = f x := by rfl
@[ext] theorem ext {op₁ op₂ : ℬ.OpenMod G} (h : ∀ x : ↥G.pos, (op₁ x).1 = (op₂ x).1) :
    op₁ = op₂ := DFunLike.ext op₁ op₂ fun x ↦ Subtype.ext (h x)
theorem ext_apply {op₁ op₂ : ℬ.OpenMod G} (h : ∀ x : ↥G.pos, op₁ x = op₂ x) : op₁ = op₂ :=
  DFunLike.ext op₁ op₂ h
theorem map_equiv (op : ℬ.OpenMod G) ⦃x x' : ↥G.pos⦄ (h : x.1 ≈ x'.1) : op x = op x' :=
  op.map_equiv' h
theorem val_congr (op : ℬ.OpenMod G) ⦃x x' : ↥G.pos⦄ (h : x.1 ≈ x'.1) : (op x).1 = (op x').1 :=
  congrArg Subtype.val (op.map_equiv h)
theorem mem_pos (op : ℬ.OpenMod G) (x : ↥G.pos) : x.1 ∈ (op x).1.pos := op.mem_pos' x
theorem canonPoint_le [IsSymmIneq X] (op : ℬ.OpenMod G) (x : ↥G.pos) :
    CompSubset.canonPoint x.1 ≤ (op x).1 := CompSubset.canonPoint_le_iff.mpr (op.mem_pos x)
theorem base_le (op : ℬ.OpenMod G) (x : ↥G.pos) : (op x).1 ≤ G := op.base_le' x
theorem base_mem (op : ℬ.OpenMod G) (x : ↥G.pos) : (op x).1 ∈ ℬ.carrier := (op x).2
/-- Pointwise equality setoid on `ℬ.OpenMod G`, matching equality in `𝔽(G¹, ℬ)`. -/
instance instSetoid : Setoid (ℬ.OpenMod G) where
  r op₁ op₂ := ∀ x : ↥G.pos, (op₁ x).1 = (op₂ x).1
  iseqv := ⟨fun _ _ ↦ rfl, fun h x ↦ (h x).symm, fun h₁ h₂ x ↦ (h₁ x).trans (h₂ x)⟩
theorem equiv_def (op₁ op₂ : ℬ.OpenMod G) :
    (op₁ ≈ op₂) ↔ ∀ x : ↥G.pos, (op₁ x).1 = (op₂ x).1 := by rfl
@[simp, grind =] theorem equiv_iff_eq (op₁ op₂ : ℬ.OpenMod G) : (op₁ ≈ op₂) ↔ op₁ = op₂ :=
  ⟨ext, fun h ↦ h ▸ fun _ ↦ rfl⟩
/-- View an `op : ℬ.OpenMod G` as a `SetoidFun ↥G.pos ↥ℬ.carrier`. -/
def toSetoidFun (op : ℬ.OpenMod G) : SetoidFun ↥G.pos ↥ℬ.carrier :=
  ⟨fun x ↦ op x, fun h ↦ by rw [op.map_equiv h]⟩
theorem toSetoidFun_def (op : ℬ.OpenMod G) (x : ↥G.pos) : op.toSetoidFun x = op x := by rfl
@[simp, grind =] theorem toSetoidFun_apply (op : ℬ.OpenMod G) (x : ↥G.pos) :
    op.toSetoidFun x = op x := by rfl
theorem isOpen (op : ℬ.OpenMod G) : ℬ.IsOpen G :=
  fun x hx ↦ ⟨(op ⟨x, hx⟩).1, (op ⟨x, hx⟩).2, op.mem_pos ⟨x, hx⟩, op.base_le ⟨x, hx⟩⟩

/-- A modulus of openness `op` for `G` is covering if `G = ⋃_{x ∈ G¹} op(x)`. -/
def IsCovering (op : ℬ.OpenMod G) : Prop := G = CompSubset.iUnion (fun x : ↥G.pos ↦ (op x).1)
theorem isCovering_def (op : ℬ.OpenMod G) :
    op.IsCovering ↔ G = CompSubset.iUnion (fun x : ↥G.pos ↦ (op x).1) := by rfl
@[grind =] theorem isCovering_iff {op : ℬ.OpenMod G} :
    op.IsCovering ↔ G = CompSubset.iUnion (fun x : ↥G.pos ↦ (op x).1) := by rfl
theorem pos_iUnion (op : ℬ.OpenMod G) :
    (CompSubset.iUnion (fun x : ↥G.pos ↦ (op x).1)).pos = G.pos := by
  ext y; rw [CompSubset.pos_iUnion, ExtSubset.mem_iUnion_iff]
  exact ⟨fun ⟨x, hy⟩ ↦ (op.base_le x).1 hy, fun hy ↦ ⟨⟨y, hy⟩, op.mem_pos ⟨y, hy⟩⟩⟩
theorem neg_le_iInter (op : ℬ.OpenMod G) :
    G.neg ≤ ExtSubset.iInter (fun x : ↥G.pos ↦ (op x).1.neg) :=
  fun _ hz ↦ ExtSubset.mem_iInter_iff.mpr fun x ↦ (op.base_le x).2 hz
theorem iUnion_le (op : ℬ.OpenMod G) : CompSubset.iUnion (fun x : ↥G.pos ↦ (op x).1) ≤ G :=
  ⟨(op.pos_iUnion).le, op.neg_le_iInter⟩
theorem isCovering_iff_iInter_neg_le (op : ℬ.OpenMod G) :
    op.IsCovering ↔ ExtSubset.iInter (fun x : ↥G.pos ↦ (op x).1.neg) ≤ G.neg := by
  rw [isCovering_def]
  exact ⟨fun h ↦ (CompSubset.le_iff.mp h.le).2,
    fun h ↦ le_antisymm (CompSubset.le_iff.mpr ⟨(op.pos_iUnion).ge, h⟩) op.iUnion_le⟩
theorem isCovering_of_isOneTight (op : ℬ.OpenMod G) (ht : G.IsOneTight) : op.IsCovering := by
  rw [isCovering_iff_iInter_neg_le]; intro z hz; refine ht z fun hzG ↦ ?_
  exact Ineq.irrefl z (((op ⟨z, hzG⟩).1).disj z (op.mem_pos ⟨z, hzG⟩) z
    (ExtSubset.mem_iInter_iff.mp hz ⟨z, hzG⟩))
theorem isCovering_iff_isOneTight_of_forall_base_isOneTight (op : ℬ.OpenMod G)
    (ht : ∀ B ∈ ℬ.carrier, B.IsOneTight) : op.IsCovering ↔ G.IsOneTight :=
  ⟨fun hcov z hzG ↦ (op.isCovering_iff_iInter_neg_le.mp hcov)
      (ExtSubset.mem_iInter_iff.mpr fun x ↦
        ht (op x).1 (op x).2 z fun hzpos ↦ hzG ((op.base_le x).1 hzpos)),
   op.isCovering_of_isOneTight⟩
end Basic

/-- Transport a modulus of openness along an equality `G = H` of complemented subsets. -/
def cast {ℬ : CSBase X} {G H : CompSubset X} (h : G = H) (op : ℬ.OpenMod G) : ℬ.OpenMod H :=
  ⟨fun x ↦ op ⟨x.1, h ▸ x.2⟩, fun {_ _} hxx' ↦ op.map_equiv hxx',
   fun x ↦ by cases h; exact op.mem_pos x, fun x ↦ by cases h; exact op.base_le x⟩
theorem cast_def {ℬ : CSBase X} {G H : CompSubset X} (h : G = H) (op : ℬ.OpenMod G)
    (x : ↥H.pos) : op.cast h x = op ⟨x.1, h ▸ x.2⟩ := by rfl
@[simp, grind =] theorem cast_apply {ℬ : CSBase X} {G H : CompSubset X} (h : G = H)
    (op : ℬ.OpenMod G) (x : ↥H.pos) : op.cast h x = op ⟨x.1, h ▸ x.2⟩ := by rfl
@[simp, grind =] theorem cast_rfl {ℬ : CSBase X} {G : CompSubset X} (op : ℬ.OpenMod G) :
    op.cast rfl = op := ext fun _ ↦ rfl
theorem cast_trans {ℬ : CSBase X} {G H K : CompSubset X} (hGH : G = H) (hHK : H = K)
    (op : ℬ.OpenMod G) : (op.cast hGH).cast hHK = op.cast (hGH.trans hHK) := by
  subst hGH; subst hHK; rw [cast_rfl, cast_rfl]
@[simp, grind =] theorem cast_symm {ℬ : CSBase X} {G H : CompSubset X} (h : G = H)
    (op : ℬ.OpenMod G) : (op.cast h).cast h.symm = op := by rw [cast_trans, cast_rfl]
@[simp, grind =] theorem isCovering_cast_iff {ℬ : CSBase X} {G H : CompSubset X} (h : G = H)
    (op : ℬ.OpenMod G) : (op.cast h).IsCovering ↔ op.IsCovering := by subst h; rw [cast_rfl]

/-- Extensionality requirement for an indexed family of moduli of openness. -/
def IsFamilyExt {ℬ : CSBase X} {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (op : ∀ i : I, ℬ.OpenMod (G i)) : Prop :=
  ∀ ⦃i j : I⦄, i ≈ j → ∀ (x : X) (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos),
    op i ⟨x, hxi⟩ = op j ⟨x, hxj⟩
theorem isFamilyExt_def {ℬ : CSBase X} {I : Type v} [Setoid I] {G : SetoidFun I (CompSubset X)}
    (op : ∀ i : I, ℬ.OpenMod (G i)) :
    IsFamilyExt op ↔ ∀ ⦃i j : I⦄, i ≈ j → ∀ (x : X) (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos),
      op i ⟨x, hxi⟩ = op j ⟨x, hxj⟩ := by rfl
theorem isFamilyExt_ofEq {ℬ : CSBase X} {I : Type v}
    {G : @SetoidFun I (CompSubset X) (Ineq.ofEq I).toSetoid inferInstance}
    (op : ∀ i : I, ℬ.OpenMod (G i)) :
    @IsFamilyExt X _ _ ℬ I (Ineq.ofEq I).toSetoid G op := fun {_ _} hij _ _ _ ↦ by cases hij; rfl
end OpenMod

/-- The extensional set `Mod(G) ⊆ 𝔽(G¹, ℬ)` of moduli of openness for `G` with respect to `ℬ`. -/
def openModSet (ℬ : CSBase X) (G : CompSubset X) : ExtSubset (SetoidFun ↥G.pos ↥ℬ.carrier) where
  carrier := {φ | ∀ x : ↥G.pos, x.1 ∈ (φ x).1.pos ∧ (φ x).1 ≤ G}
  isExt' {_ _} hφψ hφ x := by rw [← (CompSubset.equiv_iff_eq _ _).mp (hφψ x)]; exact hφ x
theorem openModSet_def (ℬ : CSBase X) (G : CompSubset X) (φ : SetoidFun ↥G.pos ↥ℬ.carrier) :
    φ ∈ ℬ.openModSet G ↔ ∀ x : ↥G.pos, x.1 ∈ (φ x).1.pos ∧ (φ x).1 ≤ G := by rfl
@[simp, grind =] theorem mem_openModSet_iff {ℬ : CSBase X} {G : CompSubset X}
    {φ : SetoidFun ↥G.pos ↥ℬ.carrier} :
    φ ∈ ℬ.openModSet G ↔ ∀ x : ↥G.pos, x.1 ∈ (φ x).1.pos ∧ (φ x).1 ≤ G := by rfl

/-- Canonical equivalence between bundled `ℬ.OpenMod G` and `↥(ℬ.openModSet G)`. -/
def OpenMod.equivOpenModSet (ℬ : CSBase X) (G : CompSubset X) :
    ℬ.OpenMod G ≃ ↥(ℬ.openModSet G) where
  toFun op := ⟨op.toSetoidFun, fun x ↦ ⟨op.mem_pos x, op.base_le x⟩⟩
  invFun φ := ⟨fun x ↦ φ.1 x,
    fun {_ _} h ↦ Subtype.ext ((CompSubset.equiv_iff_eq _ _).mp (φ.1.map_equiv h)),
    fun x ↦ (φ.2 x).1, fun x ↦ (φ.2 x).2⟩
  left_inv _ := OpenMod.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
@[simp, grind =] theorem OpenMod.equivOpenModSet_apply_coe {ℬ : CSBase X} {G : CompSubset X}
    (op : ℬ.OpenMod G) (x : ↥G.pos) : ((OpenMod.equivOpenModSet ℬ G op).1 x) = op x := by rfl
@[simp, grind =] theorem OpenMod.equivOpenModSet_symm_apply {ℬ : CSBase X} {G : CompSubset X}
    (φ : ↥(ℬ.openModSet G)) (x : ↥G.pos) :
    (OpenMod.equivOpenModSet ℬ G).symm φ x = φ.1 x := by rfl

/-- Under standard Lean axioms, `G` is `𝒯_ℬ`-open iff `ℬ.OpenMod G` is nonempty. -/
theorem isOpen_iff_nonempty_openMod (ℬ : CSBase X) (G : CompSubset X) :
    ℬ.IsOpen G ↔ Nonempty (ℬ.OpenMod G) := by
  refine ⟨fun hG ↦ ?_, fun ⟨op⟩ ↦ op.isOpen⟩
  classical
  let sG : Setoid ↥G.pos := inferInstance
  let rep : ↥G.pos → ↥G.pos := fun x ↦ (Quotient.mk sG x).out
  have hrep_eq : ∀ x : ↥G.pos, (rep x).1 ≈ x.1 := fun x ↦ @Quotient.mk_out ↥G.pos sG x
  have hrep_c : ∀ ⦃x x' : ↥G.pos⦄, x.1 ≈ x'.1 → rep x = rep x' := fun {x x'} h ↦
    congrArg Quotient.out (@Quotient.sound ↥G.pos sG x x' h)
  let B : ↥G.pos → ↥ℬ.carrier := fun x ↦
    let rx := rep x; ⟨Classical.choose (hG rx.1 rx.2), (Classical.choose_spec (hG rx.1 rx.2)).1⟩
  exact ⟨⟨B, fun {_ _} h ↦ by dsimp [B]; rw [hrep_c h],
    fun x ↦ (B x).1.pos.isExt (hrep_eq x) (Classical.choose_spec (hG (rep x).1 (rep x).2)).2.1,
    fun x ↦ (Classical.choose_spec (hG (rep x).1 (rep x).2)).2.2⟩⟩
end CanonicalOpenAndModuli

/-! ### Metric-base specialization (`CSBase.ofMetric` vs `CompSubset.BaseModulus`) -/

section MetricBridge
variable {X : Type u} [MetricSpace X]

private def toMetricBallSet (B : ↥(CSBase.ofMetric X).carrier) : ↥(CompSubset.metricBallSet X) :=
  ⟨B.1, (CSBase.carrier_ofMetric X) ▸ B.2⟩
private def ofMetricBallSet (B : ↥(CompSubset.metricBallSet X)) : ↥(CSBase.ofMetric X).carrier :=
  ⟨B.1, (CSBase.carrier_ofMetric X).symm ▸ B.2⟩

/-- Openness with respect to `CSBase.ofMetric X` coincides with `CompSubset.IsMetricOpen`. -/
theorem ofMetric_isOpen_iff (G : CompSubset X) :
    (CSBase.ofMetric X).IsOpen G ↔ G.IsMetricOpen := by
  rw [isOpen_def, CSBase.carrier_ofMetric X]; refine ⟨fun hG x hxG ↦ ?_, fun hG x hxG ↦ ?_⟩
  · rcases hG x hxG with ⟨_, ⟨x', ε', _, rfl⟩, hxB, hBG⟩
    exact ⟨ε' - dist x' x, (CompSubset.OpenMod.metricBall x' ε').pos ⟨x, hxB⟩,
      ((CompSubset.OpenMod.metricBall x' ε').ball_le ⟨x, hxB⟩).trans hBG⟩
  · rcases hG x hxG with ⟨ε, hε, hBG⟩
    exact ⟨CompSubset.metricBall x ε, CompSubset.metricBall_mem_metricBallSet x hε,
      CompSubset.canonPoint_le_iff.mp (CompSubset.canonPoint_le_metricBall x hε), hBG⟩
theorem openColl_ofMetric : (CSBase.ofMetric X).openColl = CompSubset.metricOpenColl X :=
  ExtSubset.ext fun G ↦ by
    rw [mem_openColl_iff, CompSubset.mem_metricOpenColl_iff, ofMetric_isOpen_iff]

/-- Canonical equivalence between `(CSBase.ofMetric X).OpenMod G` and `G.BaseModulus`. -/
noncomputable def OpenMod.equivMetricBaseModulus (G : CompSubset X) :
    (CSBase.ofMetric X).OpenMod G ≃ G.BaseModulus where
  toFun op := ⟨fun y ↦ toMetricBallSet (op y),
    fun y ↦ CompSubset.canonPoint_le_iff.mpr (op.mem_pos y), fun y ↦ op.base_le y⟩
  invFun β := ⟨fun y ↦ ofMetricBallSet (β y),
    fun {_ _} h ↦ congrArg (ofMetricBallSet ∘ β) (Subtype.ext h),
    fun y ↦ CompSubset.canonPoint_le_iff.mp (β.point_le y), fun y ↦ β.ball_le y⟩
  left_inv _ := OpenMod.ext fun _ ↦ rfl
  right_inv _ := CompSubset.BaseModulus.ext (funext fun _ ↦ Subtype.ext rfl)
@[simp, grind =] theorem OpenMod.val_equivMetricBaseModulus_apply {G : CompSubset X}
    (op : (CSBase.ofMetric X).OpenMod G) (y : ↥G.pos) :
    (OpenMod.equivMetricBaseModulus G op y).1 = (op y).1 := by rfl
@[simp, grind =] theorem OpenMod.val_equivMetricBaseModulus_symm_apply {G : CompSubset X}
    (β : G.BaseModulus) (y : ↥G.pos) :
    ((OpenMod.equivMetricBaseModulus G).symm β y).1 = (β y).1 := by rfl
@[simp, grind =] theorem OpenMod.equivMetricBaseModulus_isCovering_iff {G : CompSubset X}
    (op : (CSBase.ofMetric X).OpenMod G) :
    (OpenMod.equivMetricBaseModulus G op).IsCovering ↔ op.IsCovering := by
  rw [CompSubset.BaseModulus.isCovering_def, OpenMod.isCovering_def]
  simp only [val_equivMetricBaseModulus_apply]
end MetricBridge

/-! ### Induced `CSTopology`, canonical moduli, and Myhill's unique choice principle -/

section InducedCSTopology
variable {X : Type u} [Ineq X] [IsExtIneq X]

/-- Modulus of openness `op_{(X, ∅_X)} := β_X` for `CompSubset.topSubset X`. -/
def OpenMod.topSubset (ℬ : CSBase X) : ℬ.OpenMod (CompSubset.topSubset X) :=
  ⟨fun x ↦ ℬ.βX x.1, fun {_ _} h ↦ ℬ.βX_congr h, fun x ↦ ℬ.mem_pos_βX x.1, fun x ↦ ℬ.βX_le x.1⟩
theorem OpenMod.topSubset_def (ℬ : CSBase X) (x : ↥(CompSubset.topSubset X).pos) :
    OpenMod.topSubset ℬ x = ℬ.βX x.1 := by rfl
@[simp, grind =] theorem OpenMod.topSubset_apply (ℬ : CSBase X) (x : ↥(ExtSubset.univ X)) :
    @DFunLike.coe (ℬ.OpenMod (CompSubset.topSubset X)) (↥(ExtSubset.univ X)) (fun _ ↦ ↥ℬ.carrier)
      OpenMod.instFunLike (OpenMod.topSubset ℬ) x = ℬ.βX x.1 := by rfl
theorem OpenMod.isCovering_topSubset_iff (ℬ : CSBase X) :
    (OpenMod.topSubset ℬ).IsCovering ↔ ℬ.IsCoveringTop := by
  rw [OpenMod.isCovering_iff_iInter_neg_le, ℬ.isCoveringTop_iff_iInter_neg_le]
  exact ⟨fun h y hy ↦ h (ExtSubset.mem_iInter_iff.mpr fun x ↦ by
      rw [OpenMod.topSubset_def]; exact ExtSubset.mem_iInter_iff.mp hy x.1),
    fun h y hy ↦ h (ExtSubset.mem_iInter_iff.mpr fun x ↦ by
      have hx := ExtSubset.mem_iInter_iff.mp hy ⟨x, ExtSubset.mem_univ x⟩
      rwa [OpenMod.topSubset_def] at hx)⟩
theorem OpenMod.isCovering_topSubset (ℬ : CSBase X) : (OpenMod.topSubset ℬ).IsCovering :=
  (OpenMod.isCovering_topSubset_iff ℬ).mpr ℬ.isCoveringTop
theorem isOpen_topSubset (ℬ : CSBase X) : ℬ.IsOpen (CompSubset.topSubset X) :=
  (OpenMod.topSubset ℬ).isOpen

/-- Modulus of openness `op_{(∅_X, X)} := β_{∅_X}` for `CompSubset.botSubset X`. -/
def OpenMod.botSubset (ℬ : CSBase X) : ℬ.OpenMod (CompSubset.botSubset X) :=
  ⟨ℬ.βEmpty, fun {_ _} h ↦ ℬ.βEmpty_congr h, ℬ.mem_pos_βEmpty, ℬ.βEmpty_le⟩
theorem OpenMod.botSubset_def (ℬ : CSBase X) (x : ↥(CompSubset.botSubset X).pos) :
    OpenMod.botSubset ℬ x = ℬ.βEmpty x := by rfl
@[simp, grind =] theorem OpenMod.botSubset_apply (ℬ : CSBase X) (x : ↥(ExtSubset.extEmpty X)) :
    @DFunLike.coe (ℬ.OpenMod (CompSubset.botSubset X)) (↥(ExtSubset.extEmpty X))
      (fun _ ↦ ↥ℬ.carrier) OpenMod.instFunLike (OpenMod.botSubset ℬ) x = ℬ.βEmpty x := by rfl
theorem OpenMod.isCovering_botSubset_iff (ℬ : CSBase X) :
    (OpenMod.botSubset ℬ).IsCovering ↔ ℬ.IsCoveringBot := by
  rw [OpenMod.isCovering_def, ℬ.isCoveringBot_def, eq_comm]; rfl
theorem OpenMod.isCovering_botSubset (ℬ : CSBase X) : (OpenMod.botSubset ℬ).IsCovering :=
  (OpenMod.isCovering_botSubset_iff ℬ).mpr ℬ.isCoveringBot
theorem isOpen_botSubset (ℬ : CSBase X) : ℬ.IsOpen (CompSubset.botSubset X) :=
  (OpenMod.botSubset ℬ).isOpen

private lemma βInter_heq (ℬ : CSBase X) {B B' C C' : ↥ℬ.carrier} (hB : B = B') (hC : C = C')
    (z : X) (hz : z ∈ B.1.pos.inter C.1.pos) (z' : X) (hz' : z' ∈ B'.1.pos.inter C'.1.pos)
    (hzz' : z ≈ z') : ℬ.βInter B C ⟨z, hz⟩ = ℬ.βInter B' C' ⟨z', hz'⟩ := by
  subst hB; subst hC; exact ℬ.βInter_congr B C hzz'

/-- Modulus of openness `z ↦ β_{op_G(z), op_H(z)}(z)` for `G ∩ H`. -/
def OpenMod.inter {ℬ : CSBase X} {G H : CompSubset X}
    (opG : ℬ.OpenMod G) (opH : ℬ.OpenMod H) : ℬ.OpenMod (G.inter H) where
  toFun z := ℬ.βInter (opG ⟨z.1, z.2.1⟩) (opH ⟨z.1, z.2.2⟩)
    ⟨z.1, opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩
  map_equiv' {z z'} h := βInter_heq ℬ (opG.map_equiv h) (opH.map_equiv h) z.1
    ⟨opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩ z'.1
    ⟨opG.mem_pos ⟨z'.1, z'.2.1⟩, opH.mem_pos ⟨z'.1, z'.2.2⟩⟩ h
  mem_pos' z := ℬ.mem_pos_βInter _ _ ⟨z.1, opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩
  base_le' z := (ℬ.βInter_le _ _
    ⟨z.1, opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩).trans
    (le_inf (inf_le_left.trans (opG.base_le ⟨z.1, z.2.1⟩))
      (inf_le_right.trans (opH.base_le ⟨z.1, z.2.2⟩)))
theorem OpenMod.inter_def {ℬ : CSBase X} {G H : CompSubset X}
    (opG : ℬ.OpenMod G) (opH : ℬ.OpenMod H) (z : ↥(G.inter H).pos) :
    opG.inter opH z = ℬ.βInter (opG ⟨z.1, z.2.1⟩) (opH ⟨z.1, z.2.2⟩)
      ⟨z.1, opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩ := by rfl
@[simp, grind =] theorem OpenMod.inter_apply {ℬ : CSBase X} {G H : CompSubset X}
    (opG : ℬ.OpenMod G) (opH : ℬ.OpenMod H) (z : ↥(G.pos.inter H.pos)) :
    @DFunLike.coe (ℬ.OpenMod (G.inter H)) (↥(G.pos.inter H.pos)) (fun _ ↦ ↥ℬ.carrier)
      OpenMod.instFunLike (opG.inter opH) z =
      ℬ.βInter (opG ⟨z.1, z.2.1⟩) (opH ⟨z.1, z.2.2⟩)
        ⟨z.1, opG.mem_pos ⟨z.1, z.2.1⟩, opH.mem_pos ⟨z.1, z.2.2⟩⟩ := by rfl

theorem IsOpen.inter {ℬ : CSBase X} {G H : CompSubset X}
    (hG : ℬ.IsOpen G) (hH : ℬ.IsOpen H) : ℬ.IsOpen (G.inter H) := by
  rintro z ⟨hzG, hzH⟩
  rcases hG z hzG with ⟨B, hB, hzB, hBG⟩; rcases hH z hzH with ⟨C, hC, hzC, hCH⟩
  exact ⟨(ℬ.βInter ⟨B, hB⟩ ⟨C, hC⟩ ⟨z, hzB, hzC⟩).1, ℬ.βInter_mem ⟨B, hB⟩ ⟨C, hC⟩ ⟨z, hzB, hzC⟩,
    ℬ.mem_pos_βInter ⟨B, hB⟩ ⟨C, hC⟩ ⟨z, hzB, hzC⟩,
    (ℬ.βInter_le ⟨B, hB⟩ ⟨C, hC⟩ ⟨z, hzB, hzC⟩).trans
      (le_inf (inf_le_left.trans hBG) (inf_le_right.trans hCH))⟩
theorem isOpen_iUnion {ℬ : CSBase X} {I : Sort v} {G : I → CompSubset X}
    (hG : ∀ i : I, ℬ.IsOpen (G i)) : ℬ.IsOpen (CompSubset.iUnion G) := by
  intro x hx; rcases ExtSubset.mem_iUnion_iff.mp hx with ⟨i, hxi⟩
  rcases hG i x hxi with ⟨B, hB, hxB, hBG⟩; exact ⟨B, hB, hxB, compSubset_le_iUnion i hBG⟩
theorem IsOpen.union {ℬ : CSBase X} {G H : CompSubset X}
    (hG : ℬ.IsOpen G) (hH : ℬ.IsOpen H) : ℬ.IsOpen (G.union H) := by
  have heq : G.union H = CompSubset.iUnion (fun b : Bool ↦ cond b H G) :=
    (CompSubset.iUnion_bool_eq (fun b ↦ cond b H G)).symm
  rw [heq]; exact isOpen_iUnion fun b ↦ by cases b <;> assumption
theorem isOpen_sUnion {ℬ : CSBase X} {ℱ : ExtSubset (CompSubset X)} (hℱ : ℱ ≤ ℬ.openColl) :
    ℬ.IsOpen (CompSubset.sUnion ℱ) := by
  intro x hx; rcases CompSubset.mem_pos_sUnion.mp hx with ⟨G, hG, hxG⟩
  rcases (mem_openColl_iff.mp (hℱ hG)) x hxG with ⟨B, hB, hxB, hBG⟩
  exact ⟨B, hB, hxB, compSubset_le_sUnion hG hBG⟩

/-- The canonical `CSTopology X` induced by a base `ℬ : CSBase X`. -/
def toCSTopology (ℬ : CSBase X) : CSTopology X :=
  ⟨ℬ.openColl, ℬ.isOpen_topSubset, ℬ.isOpen_botSubset, fun hG hH ↦ hG.inter hH,
   fun _ hG ↦ isOpen_iUnion hG⟩
@[simp, grind =] theorem carrier_toCSTopology (ℬ : CSBase X) :
    ℬ.toCSTopology.carrier = ℬ.openColl := by rfl
@[simp, grind =] theorem mem_toCSTopology_iff {ℬ : CSBase X} {G : CompSubset X} :
    G ∈ ℬ.toCSTopology ↔ ℬ.IsOpen G := by rfl

/-- Constant modulus of openness `op_B(x) := B` for any basic complemented subset `B ∈ ℬ`. -/
def OpenMod.ofBase (ℬ : CSBase X) (B : ↥ℬ.carrier) : ℬ.OpenMod B.1 :=
  ⟨fun _ ↦ B, fun _ _ _ ↦ rfl, fun x ↦ x.2, fun _ ↦ le_rfl⟩
theorem OpenMod.ofBase_def (ℬ : CSBase X) (B : ↥ℬ.carrier) (x : ↥B.1.pos) :
    OpenMod.ofBase ℬ B x = B := by rfl
@[simp, grind =] theorem OpenMod.ofBase_apply (ℬ : CSBase X) (B : ↥ℬ.carrier) (x : ↥B.1.pos) :
    OpenMod.ofBase ℬ B x = B := by rfl
theorem isOpen_of_mem (ℬ : CSBase X) {B : CompSubset X} (hB : B ∈ ℬ.carrier) : ℬ.IsOpen B :=
  (OpenMod.ofBase ℬ ⟨B, hB⟩).isOpen
theorem carrier_le_openColl (ℬ : CSBase X) : ℬ.carrier ≤ ℬ.openColl :=
  fun _ hB ↦ ℬ.mem_openColl_iff.mpr (ℬ.isOpen_of_mem hB)
theorem base_mem_toCSTopology (ℬ : CSBase X) {B : CompSubset X} (hB : B ∈ ℬ.carrier) :
    B ∈ ℬ.toCSTopology := ℬ.mem_toCSTopology_iff.mpr (ℬ.isOpen_of_mem hB)

theorem OpenMod.isCovering_ofBase_iff_constructive (ℬ : CSBase X) (B : ↥ℬ.carrier) :
    (OpenMod.ofBase ℬ B).IsCovering ↔ ∀ y : X, (B.1.IsInhabited → y ∈ B.1.neg) → y ∈ B.1.neg := by
  rw [OpenMod.isCovering_iff_iInter_neg_le]
  exact ⟨fun h y hy ↦ h (ExtSubset.mem_iInter_iff.mpr fun x ↦ by
      rw [OpenMod.ofBase_apply]; exact hy ⟨x.1, x.2⟩),
    fun h y hy ↦ h y fun ⟨x, hx⟩ ↦ by
      have hm := ExtSubset.mem_iInter_iff.mp hy ⟨x, hx⟩; rwa [OpenMod.ofBase_apply] at hm⟩
/-- `OpenMod.ofBase ℬ B` is covering iff `B` is inhabited or `B⁰ = X`. -/
theorem OpenMod.isCovering_ofBase_iff (ℬ : CSBase X) (B : ↥ℬ.carrier) :
    (OpenMod.ofBase ℬ B).IsCovering ↔ B.1.IsInhabited ∨ B.1.neg = ExtSubset.univ X := by
  rw [OpenMod.isCovering_ofBase_iff_constructive]; refine ⟨fun h ↦ ?_, fun h y hy ↦ ?_⟩
  · by_cases hi : B.1.IsInhabited
    · exact Or.inl hi
    · exact Or.inr (ExtSubset.ext fun y ↦
        ⟨fun _ ↦ ExtSubset.mem_univ y, fun _ ↦ h y fun h' ↦ False.elim (hi h')⟩)
  · exact h.elim hy fun hu ↦ by rw [hu]; exact ExtSubset.mem_univ y
theorem OpenMod.isCovering_ofBase_of_isInhabited (ℬ : CSBase X) (B : ↥ℬ.carrier)
    (hB : B.1.IsInhabited) : (OpenMod.ofBase ℬ B).IsCovering :=
  (OpenMod.isCovering_ofBase_iff_constructive ℬ B).mpr fun _ hy ↦ hy hB
theorem OpenMod.isCovering_ofBase_of_isOneTight (ℬ : CSBase X) (B : ↥ℬ.carrier)
    (hB : B.1.IsOneTight) : (OpenMod.ofBase ℬ B).IsCovering :=
  (OpenMod.ofBase ℬ B).isCovering_of_isOneTight hB
theorem IsCoveringInter.isCovering_ofBase {ℬ : CSBase X} (hcov : ℬ.IsCoveringInter)
    (B : ↥ℬ.carrier) : (OpenMod.ofBase ℬ B).IsCovering := by
  rw [OpenMod.isCovering_iff_iInter_neg_le]; intro y hy
  exact ((ℬ.isCoveringInter_iff_iInter_neg_le.mp hcov B B)
    (ExtSubset.mem_iInter_iff.mpr fun z ↦ by
      have hyz := ExtSubset.mem_iInter_iff.mp hy ⟨z.1, z.2.1⟩
      rw [OpenMod.ofBase_apply] at hyz; exact (ℬ.βInter_le B B z).2 (Or.inl hyz))).elim id id

theorem OpenMod.isCovering_inter_ofBase_iff_isCoveringInter (ℬ : CSBase X) :
    (∀ B C : ↥ℬ.carrier, ((OpenMod.ofBase ℬ B).inter (OpenMod.ofBase ℬ C)).IsCovering) ↔
      ℬ.IsCoveringInter := by
  rw [ℬ.isCoveringInter_def]
  exact ⟨fun h B C ↦ (OpenMod.isCovering_def _).mp (h B C),
    fun h B C ↦ (OpenMod.isCovering_def _).mpr (h B C)⟩
theorem IsCoveringInter.isCovering_inter_ofBase {ℬ : CSBase X} (hcov : ℬ.IsCoveringInter)
    (B C : ↥ℬ.carrier) : ((OpenMod.ofBase ℬ B).inter (OpenMod.ofBase ℬ C)).IsCovering :=
  (OpenMod.isCovering_inter_ofBase_iff_isCoveringInter ℬ).mpr hcov B C

theorem myhill_index_equiv {I : Type v} [Ineq I] [IsDiscreteIneq I]
    {G : SetoidFun I (CompSubset X)}
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {i j : I} {x : X} (hxi : x ∈ (G i).pos) (hxj : x ∈ (G j).pos) : i ≈ j :=
  (IsDiscreteIneq.discrete i j).resolve_right fun hij ↦
    ExtSubset.notMem_extEmpty x ((hdisj i j hij).1 ⟨hxi, hxj⟩)

private lemma app_coll_congr {ℬ : CSBase X} {A B : CompSubset X} (h : A = B)
    (hA : A ∈ ℬ.toCSTopology) (hB : B ∈ ℬ.toCSTopology)
    (op : ∀ H : ↥ℬ.toCSTopology, ℬ.OpenMod H.1) (x : X) (hxA : x ∈ A.pos) (hxB : x ∈ B.pos) :
    op ⟨A, hA⟩ ⟨x, hxA⟩ = op ⟨B, hB⟩ ⟨x, hxB⟩ := by cases h; rfl

theorem OpenMod.isFamilyExt_of_coll {ℬ : CSBase X} {I : Type v} [Setoid I]
    {G : SetoidFun I (CompSubset X)} (hopen : ∀ i : I, ℬ.IsOpen (G i))
    (op : ∀ H : ↥ℬ.toCSTopology, ℬ.OpenMod H.1) :
    OpenMod.IsFamilyExt (fun i ↦ op ⟨G i, ℬ.mem_toCSTopology_iff.mpr (hopen i)⟩) :=
  fun {_ _} hij x hxi hxj ↦
    app_coll_congr ((CompSubset.equiv_iff_eq _ _).mp (G.map_equiv hij)) _ _ op x hxi hxj

section Myhill
variable {ℬ : CSBase X} {I : Type v} [Ineq I] [IsDiscreteIneq I] {G : SetoidFun I (CompSubset X)}

/-- Modulus of openness `op_∪` on `⋃ i, G i` via Myhill's unique choice principle. -/
noncomputable def OpenMod.myhillUnion
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {op : ∀ i : I, ℬ.OpenMod (G i)} (hop : OpenMod.IsFamilyExt op) :
    ℬ.OpenMod (CompSubset.iUnion G) where
  toFun x := let hx := ExtSubset.mem_iUnion_iff.mp x.2
    op (Classical.choose hx) ⟨x.1, Classical.choose_spec hx⟩
  map_equiv' {x x'} hxx' := by
    let hx := ExtSubset.mem_iUnion_iff.mp x.2; let hx' := ExtSubset.mem_iUnion_iff.mp x'.2
    have hx'i : x'.1 ∈ (G (Classical.choose hx)).pos :=
      (G (Classical.choose hx)).pos.isExt hxx' (Classical.choose_spec hx)
    exact ((op (Classical.choose hx)).map_equiv hxx').trans
      (hop (myhill_index_equiv hdisj hx'i (Classical.choose_spec hx')) x'.1 hx'i _)
  mem_pos' x := let hx := ExtSubset.mem_iUnion_iff.mp x.2
    (op (Classical.choose hx)).mem_pos ⟨x.1, Classical.choose_spec hx⟩
  base_le' x := let hx := ExtSubset.mem_iUnion_iff.mp x.2
    compSubset_le_iUnion _ ((op (Classical.choose hx)).base_le ⟨x.1, Classical.choose_spec hx⟩)
theorem OpenMod.myhillUnion_eq_of_mem
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {op : ∀ i : I, ℬ.OpenMod (G i)} (hop : OpenMod.IsFamilyExt op)
    (i : I) (x : X) (hxi : x ∈ (G i).pos) :
    OpenMod.myhillUnion hdisj hop ⟨x, ExtSubset.mem_iUnion_iff.mpr ⟨i, hxi⟩⟩ = op i ⟨x, hxi⟩ :=
  let hex : ∃ j : I, x ∈ (G j).pos := ⟨i, hxi⟩
  hop (myhill_index_equiv hdisj (Classical.choose_spec hex) hxi) x (Classical.choose_spec hex) hxi
/-- Myhill's unique choice principle for covering moduli of openness on `⋃ i, G i`. -/
theorem OpenMod.isCovering_myhillUnion
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    {op : ∀ i : I, ℬ.OpenMod (G i)} (hop : OpenMod.IsFamilyExt op)
    (hcov : ∀ i : I, (op i).IsCovering) : (OpenMod.myhillUnion hdisj hop).IsCovering := by
  rw [OpenMod.isCovering_iff_iInter_neg_le]; intro k hk
  rw [CompSubset.neg_iUnion, ExtSubset.mem_iInter_iff]; intro i
  refine ((op i).isCovering_iff_iInter_neg_le.mp (hcov i))
    (ExtSubset.mem_iInter_iff.mpr fun z ↦ ?_)
  have hkz := ExtSubset.mem_iInter_iff.mp hk ⟨z.1, ExtSubset.mem_iUnion_iff.mpr ⟨i, z.2⟩⟩
  rwa [OpenMod.myhillUnion_eq_of_mem hdisj hop i z.1 z.2] at hkz
theorem OpenMod.isCovering_myhillUnion_of_coll (hopen : ∀ i : I, ℬ.IsOpen (G i))
    (hdisj : ∀ i j : I, i ≠ᵢ j → (G i).inter (G j) ≤ CompSubset.botSubset X)
    (op : ∀ H : ↥ℬ.toCSTopology, ℬ.OpenMod H.1)
    (hcov : ∀ i : I, (op ⟨G i, ℬ.mem_toCSTopology_iff.mpr (hopen i)⟩).IsCovering) :
    (OpenMod.myhillUnion hdisj (OpenMod.isFamilyExt_of_coll hopen op)).IsCovering :=
  OpenMod.isCovering_myhillUnion hdisj (OpenMod.isFamilyExt_of_coll hopen op) hcov
end Myhill

theorem restrict_toCSTopology_le_toCSTopology_restrict (ℬ : CSBase X) (A : ExtSubset X) :
    ℬ.toCSTopology.restrict A ≤ (ℬ.restrict A).toCSTopology := by
  intro H hH; rcases CSTopology.mem_restrict_iff.mp hH with ⟨G, hG, rfl⟩
  rw [mem_toCSTopology_iff, isOpen_def] at hG ⊢; intro a ha
  rcases hG a.1 (ExtSubset.mem_preimage_iff.mp ha) with ⟨B, hB, haB, hBG⟩
  exact ⟨CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B,
    by rw [carrier_restrict]; exact ℬ.preimage_incl_mem_restrictCarrier A hB,
    ExtSubset.mem_preimage_iff.mpr haB,
    CompSubset.preimage_mono A.isStronglyExtensional_incl.1 hBG⟩
theorem isCSContinuous_incl_restrict (ℬ : CSBase X) (A : ExtSubset X) :
    IsCSContinuous (ℬ.restrict A).toCSTopology ℬ.toCSTopology A.incl :=
  (ℬ.toCSTopology.restrict_le_iff_isCSContinuous A (ℬ.restrict A).toCSTopology).mp
    (ℬ.restrict_toCSTopology_le_toCSTopology_restrict A)
end InducedCSTopology
end CSBase

/-- Underlying `CSSpace` induced by forgetting the base of a `CSBSpace` to its `CSTopology`. -/
@[reducible] def CSBSpace.toCSSpace (X : CSBSpace.{u}) : CSSpace.{u} :=
  CSSpace.of X.carrier X.base.toCSTopology

/-! ### Disjoint union `CSBOpenModPair` (`⋃_{G ∈ 𝒯_ℬ} Mod(G)`) -/

/-- An open complemented subset `G` paired with `op_G : ℬ.OpenMod G` in `⋃_{G ∈ 𝒯_ℬ} Mod(G)`. -/
structure CSBOpenModPair {X : Type u} [Ineq X] [IsExtIneq X] (ℬ : CSBase X) where
  /-- The underlying `𝒯_ℬ`-open complemented subset `G`. -/
  subset : CompSubset X
  /-- The modulus of openness `op_G` for `subset`. -/
  mod : ℬ.OpenMod subset

namespace CSBOpenModPair
variable {X : Type u} [Ineq X] [IsExtIneq X] {ℬ : CSBase X}
theorem ext_cast {p₁ p₂ : CSBOpenModPair ℬ} (hsub : p₁.subset = p₂.subset)
    (hmod : p₁.mod.cast hsub = p₂.mod) : p₁ = p₂ := by
  cases p₁; cases p₂; cases hsub; rw [CSBase.OpenMod.cast_rfl] at hmod; cases hmod; rfl
theorem ext {p₁ p₂ : CSBOpenModPair ℬ} (hsub : p₁.subset = p₂.subset)
    (hmod : ∀ x : ↥p₂.subset.pos, (p₁.mod ⟨x.1, hsub.symm ▸ x.2⟩).1 = (p₂.mod x).1) : p₁ = p₂ :=
  ext_cast hsub (CSBase.OpenMod.ext fun x ↦ by rw [CSBase.OpenMod.cast_apply]; exact hmod x)
theorem eq_iff {p₁ p₂ : CSBOpenModPair ℬ} :
    p₁ = p₂ ↔ ∃ hsub : p₁.subset = p₂.subset, p₁.mod.cast hsub = p₂.mod :=
  ⟨fun h ↦ h ▸ ⟨rfl, CSBase.OpenMod.cast_rfl _⟩, fun ⟨hsub, hmod⟩ ↦ ext_cast hsub hmod⟩
/-- Canonical setoid on `CSBOpenModPair ℬ` matching equality in `⋃_{G ∈ 𝒯_ℬ} Mod(G)`. -/
instance instSetoid : Setoid (CSBOpenModPair ℬ) where
  r p₁ p₂ := ∃ hsub : p₁.subset = p₂.subset, p₁.mod.cast hsub = p₂.mod
  iseqv := ⟨fun p ↦ ⟨rfl, CSBase.OpenMod.cast_rfl p.mod⟩,
    fun ⟨hsub, hmod⟩ ↦ ⟨hsub.symm, by rw [← hmod, CSBase.OpenMod.cast_symm]⟩,
    fun ⟨h₁₂, hm₁₂⟩ ⟨h₂₃, hm₂₃⟩ ↦
      ⟨h₁₂.trans h₂₃, by rw [← CSBase.OpenMod.cast_trans h₁₂ h₂₃, hm₁₂, hm₂₃]⟩⟩
theorem equiv_def (p₁ p₂ : CSBOpenModPair ℬ) :
    (p₁ ≈ p₂) ↔ ∃ hsub : p₁.subset = p₂.subset, p₁.mod.cast hsub = p₂.mod := by rfl
@[simp, grind =] theorem equiv_iff_eq (p₁ p₂ : CSBOpenModPair ℬ) : (p₁ ≈ p₂) ↔ p₁ = p₂ :=
  eq_iff.symm
theorem isOpen (p : CSBOpenModPair ℬ) : ℬ.IsOpen p.subset := p.mod.isOpen
theorem mem_toCSTopology (p : CSBOpenModPair ℬ) : p.subset ∈ ℬ.toCSTopology :=
  ℬ.mem_toCSTopology_iff.mpr p.mod.isOpen

/-- Canonical `CSBOpenModPair` `((X, ∅_X), β_X)` for the top complemented subset. -/
@[expose] def topSubset (ℬ : CSBase X) : CSBOpenModPair ℬ :=
  ⟨CompSubset.topSubset X, CSBase.OpenMod.topSubset ℬ⟩
@[simp, grind =] theorem subset_topSubset (ℬ : CSBase X) :
    (topSubset ℬ).subset = CompSubset.topSubset X := rfl
@[simp, grind =] theorem mod_topSubset (ℬ : CSBase X) :
    (topSubset ℬ).mod = CSBase.OpenMod.topSubset ℬ := rfl
/-- Canonical `CSBOpenModPair` `((∅_X, X), β_{∅_X})` for the bottom complemented subset. -/
@[expose] def botSubset (ℬ : CSBase X) : CSBOpenModPair ℬ :=
  ⟨CompSubset.botSubset X, CSBase.OpenMod.botSubset ℬ⟩
@[simp, grind =] theorem subset_botSubset (ℬ : CSBase X) :
    (botSubset ℬ).subset = CompSubset.botSubset X := rfl
@[simp, grind =] theorem mod_botSubset (ℬ : CSBase X) :
    (botSubset ℬ).mod = CSBase.OpenMod.botSubset ℬ := rfl
/-- Binary intersection `(G ∩ H, op_{G ∩ H})` of two modulus pairs in `CSBOpenModPair ℬ`. -/
@[expose] def inter (p q : CSBOpenModPair ℬ) : CSBOpenModPair ℬ :=
  ⟨p.subset.inter q.subset, p.mod.inter q.mod⟩
@[simp, grind =] theorem subset_inter (p q : CSBOpenModPair ℬ) :
    (p.inter q).subset = p.subset.inter q.subset := rfl
@[simp, grind =] theorem mod_inter (p q : CSBOpenModPair ℬ) :
    (p.inter q).mod = p.mod.inter q.mod := rfl
/-- Canonical `CSBOpenModPair` `(B, op_B)` associated to a basic complemented subset `B ∈ ℬ`. -/
@[expose] def ofBase (ℬ : CSBase X) (B : ↥ℬ.carrier) : CSBOpenModPair ℬ :=
  ⟨B.1, CSBase.OpenMod.ofBase ℬ B⟩
@[simp, grind =] theorem subset_ofBase (ℬ : CSBase X) (B : ↥ℬ.carrier) :
    (ofBase ℬ B).subset = B.1 := rfl
@[simp, grind =] theorem mod_ofBase (ℬ : CSBase X) (B : ↥ℬ.carrier) :
    (ofBase ℬ B).mod = CSBase.OpenMod.ofBase ℬ B := rfl

/-- Canonical equivalence between `CSBOpenModPair ℬ` and
`Σ G : ↥ℬ.toCSTopology, ↥(ℬ.openModSet G)`. -/
def equivSigma (ℬ : CSBase X) :
    CSBOpenModPair ℬ ≃ Σ G : ↥ℬ.toCSTopology, ↥(ℬ.openModSet G.1) where
  toFun p := ⟨⟨p.subset, p.mem_toCSTopology⟩, CSBase.OpenMod.equivOpenModSet ℬ p.subset p.mod⟩
  invFun s := ⟨s.1.1, (CSBase.OpenMod.equivOpenModSet ℬ s.1.1).symm s.2⟩
  left_inv p := ext_cast rfl <| by
    rw [CSBase.OpenMod.cast_rfl]; exact (CSBase.OpenMod.equivOpenModSet ℬ p.subset).left_inv p.mod
  right_inv s := Sigma.ext (Subtype.ext rfl) <| heq_of_eq <|
    (CSBase.OpenMod.equivOpenModSet ℬ s.1.1).right_inv s.2
@[simp, grind =] theorem equivSigma_fst_val (p : CSBOpenModPair ℬ) :
    (equivSigma ℬ p).1.1 = p.subset := by rfl
@[simp, grind =] theorem equivSigma_symm_subset
    (s : Σ G : ↥ℬ.toCSTopology, ↥(ℬ.openModSet G.1)) :
    ((equivSigma ℬ).symm s).subset = s.1.1 := by rfl
end CSBOpenModPair

/-! ### Source-errata counterexamples and sharpness witnesses -/

private def principalBoolCSBase (G : CompSubset Bool) : CSBase Bool where
  carrier := (CSTopology.principalOpen G).carrier
  βX _ := ⟨CompSubset.topSubset Bool, (CSTopology.principalOpen G).topSubset_mem⟩
  βX_congr {_ _} _ := rfl
  βEmpty _ := ⟨CompSubset.botSubset Bool, (CSTopology.principalOpen G).botSubset_mem⟩
  βInter B₁ B₂ _ := ⟨B₁.1.inter B₂.1, (CSTopology.principalOpen G).inter_mem B₁.2 B₂.2⟩
  βInter_congr _ _ {_ _} _ := rfl
  mem_pos_βX x := ExtSubset.mem_univ x
  mem_pos_βEmpty u := False.elim (ExtSubset.notMem_extEmpty u.1 u.2)
  βEmpty_le _ := le_rfl
  mem_pos_βInter _ _ z := z.2
  βInter_le _ _ _ := le_rfl

/-- Counterexample on `Bool`: a covering `CSBase Bool` need not induce `IsCoveringInter` on
`A = {false}` when a basic subset is not `1`-tight. -/
theorem not_isCoveringInter_restrict_bool : ∃ ℬ : CSBase Bool, ℬ.IsCovering ∧
    ¬ (ℬ.restrict (ExtSubset.singleton false)).IsCoveringInter := by
  let G₀ : CompSubset Bool :=
    ⟨ExtSubset.singleton true, ExtSubset.extEmpty Bool, ExtSubset.disj_extEmpty _⟩
  let ℬ := principalBoolCSBase G₀
  refine ⟨ℬ, (ℬ.isCovering_iff_iInter_neg_le).mpr fun B₁ B₂ y hy ↦ ?_, fun hcovA ↦ ?_⟩
  · rcases CSTopology.mem_principalOpen_iff.mp
        ((CSTopology.principalOpen G₀).inter_mem B₁.2 B₂.2) with h1 | h0 | hG
    · exact ExtSubset.mem_iInter_iff.mp hy
        ⟨true, by change true ∈ (B₁.1.inter B₂.1).pos; rw [h1]; exact ExtSubset.mem_univ true⟩
    · change y ∈ (B₁.1.inter B₂.1).neg; rw [h0]; exact ExtSubset.mem_univ y
    · exact ExtSubset.mem_iInter_iff.mp hy ⟨true, by
        change true ∈ (B₁.1.inter B₂.1).pos; rw [hG]; exact ExtSubset.mem_singleton_self true⟩
  · let A : ExtSubset Bool := ExtSubset.singleton false
    let H₀ : ↥(ℬ.restrict A).carrier :=
      ⟨CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 G₀, by
        rw [CSBase.carrier_restrict]
        exact ℬ.preimage_incl_mem_restrictCarrier A (Or.inr (Or.inr rfl))⟩
    have ha₀ : (⟨false, ExtSubset.mem_singleton_self false⟩ : ↥A) ∈ H₀.1.neg.union H₀.1.neg :=
      ((ℬ.restrict A).isCoveringInter_iff_iInter_neg_le.mp hcovA H₀ H₀)
        (ExtSubset.mem_iInter_iff.mpr fun z ↦ by
          have hz := ExtSubset.mem_singleton_iff.mp (ExtSubset.mem_preimage_iff.mp z.2.1)
          cases (hz.symm.trans (ExtSubset.mem_singleton_iff.mp z.1.2) : true = false))
    exact ha₀.elim (fun ha ↦ ExtSubset.notMem_extEmpty false (ExtSubset.mem_preimage_iff.mp ha))
      (fun ha ↦ ExtSubset.notMem_extEmpty false (ExtSubset.mem_preimage_iff.mp ha))

/-- Counterexample on `ℝ`: for `ℬ = CSBase.ofMetric ℝ` and `A = (-1, 1)`, `B(0, 5/4)` and
`B(0, 2)` restrict equally to `A`, yet `relβInter` differs at `-1/2`. -/
theorem not_wellDefined_relRestrict_βInter_real :
    let A : ExtSubset ℝ := ExtSubset.realOpenBall 0 1
    let ℬ : CSBase ℝ := CSBase.ofMetric ℝ
    let B₁ : ↥ℬ.carrier := ⟨CompSubset.metricBall (0 : ℝ) (5 / 4),
      (CSBase.carrier_ofMetric ℝ).symm ▸ CompSubset.metricBall_mem_metricBallSet 0 (by norm_num)⟩
    let B₂ : ↥ℬ.carrier := ⟨CompSubset.metricBall (0 : ℝ) 2,
      (CSBase.carrier_ofMetric ℝ).symm ▸ CompSubset.metricBall_mem_metricBallSet 0 (by norm_num)⟩
    CompSubset.relRestrict A B₁.1 = CompSubset.relRestrict A B₂.1 ∧
      CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B₁.1 =
        CompSubset.preimage A.incl A.isStronglyExtensional_incl.1 B₂.1 ∧
      ∃ (ha₁ : (1 / 2 : ℝ) ∈ A.inter (B₁.1.pos.inter B₂.1.pos))
        (ha₂ : (1 / 2 : ℝ) ∈ A.inter (B₂.1.pos.inter B₂.1.pos)),
        (ℬ.relβInter A B₁ B₂ ⟨1 / 2, ha₁⟩).1 ≠ (ℬ.relβInter A B₂ B₂ ⟨1 / 2, ha₂⟩).1 := by
  intro A ℬ B₁ B₂
  have hrel : CompSubset.relRestrict A B₁.1 = CompSubset.relRestrict A B₂.1 := by
    apply CompSubset.ext <;> apply ExtSubset.ext <;> intro x
    · simp only [CompSubset.pos_relRestrict, ExtSubset.mem_inter_iff, A, B₁, B₂,
        ExtSubset.mem_realOpenBall_iff, CompSubset.pos_metricBall,
        ExtSubset.mem_metricOpenBall_iff, Real.dist_eq, zero_sub, abs_neg]
      exact ⟨fun ⟨hx, _⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, _⟩ ↦ ⟨hx, by linarith⟩⟩
    · simp only [CompSubset.neg_relRestrict, ExtSubset.mem_inter_iff, A, B₁, B₂,
        ExtSubset.mem_realOpenBall_iff, CompSubset.neg_metricBall,
        ExtSubset.mem_metricBallCompl_iff, Real.dist_eq, zero_sub, abs_neg]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, h⟩ ↦ ⟨hx, by linarith⟩⟩
  have hse := A.isStronglyExtensional_incl.1; have hstr := A.isStronglyExtensional_incl.2
  have hpre : CompSubset.preimage A.incl hse B₁.1 = CompSubset.preimage A.incl hse B₂.1 := by
    have himg := congrArg (CompSubset.preimage A.incl hse) hrel
    rwa [CompSubset.relRestrict_eq_image_preimage_incl,
      CompSubset.relRestrict_eq_image_preimage_incl, CompSubset.preimage_image hse hstr,
      CompSubset.preimage_image hse hstr] at himg
  have ha₁ : (1 / 2 : ℝ) ∈ A.inter (B₁.1.pos.inter B₂.1.pos) := by
    simp [A, B₁, B₂, Real.dist_eq]; norm_num
  have ha₂ : (1 / 2 : ℝ) ∈ A.inter (B₂.1.pos.inter B₂.1.pos) := ⟨ha₁.1, ha₁.2.2, ha₁.2.2⟩
  refine ⟨hrel, hpre, ha₁, ha₂, fun heq ↦ ?_⟩
  have hm₂ : (-1 / 2 : ℝ) ∈ (ℬ.relβInter A B₂ B₂ ⟨1 / 2, ha₂⟩).1.pos := by
    rw [CSBase.val_relβInter_apply, CSBase.ofMetric_real_βInter_eq (by norm_num) (by norm_num)
      B₂ B₂ rfl rfl]; simp [A, Real.dist_eq]; norm_num
  have hm₁ : (-1 / 2 : ℝ) ∈ (ℬ.relβInter A B₁ B₂ ⟨1 / 2, ha₁⟩).1.pos := heq ▸ hm₂
  rw [CSBase.val_relβInter_apply, CSBase.ofMetric_real_βInter_eq (by norm_num) (by norm_num)
    B₁ B₂ rfl rfl, CompSubset.pos_relRestrict] at hm₁
  have hb := hm₁.2
  rw [CompSubset.pos_metricBall, ExtSubset.mem_metricOpenBall_iff, Real.dist_eq, Real.dist_eq] at hb
  norm_num at hb

/-- Counterexample on `Bool`: `CSBase.OpenMod.ofBase ℬ B` fails to be covering for `B = (∅, ∅)`. -/
theorem not_isCovering_ofBase_empty_bool :
    ∃ (ℬ : CSBase Bool) (B : ↥ℬ.carrier), ¬ (CSBase.OpenMod.ofBase ℬ B).IsCovering := by
  let E : CompSubset Bool := ⟨ExtSubset.extEmpty Bool, ExtSubset.extEmpty Bool,
    ExtSubset.extEmpty_disj _⟩
  let ℬ := principalBoolCSBase E
  refine ⟨ℬ, ⟨E, Or.inr (Or.inr rfl)⟩, fun hcov ↦ ?_⟩
  rcases (CSBase.OpenMod.isCovering_ofBase_iff ℬ ⟨E, Or.inr (Or.inr rfl)⟩).mp hcov with
    ⟨x, hx⟩ | huniv
  · exact ExtSubset.notMem_extEmpty x hx
  · have ht : true ∈ E.neg := by rw [huniv]; exact ExtSubset.mem_univ true
    exact ExtSubset.notMem_extEmpty true ht

end Papers.arxiv_2312_17095
