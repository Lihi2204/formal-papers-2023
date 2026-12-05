module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v1), https://arxiv.org/abs/2307.09561v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09561.DepthBound

/-!
# Depth Bounds and Finite Tableau Universe Containment

Proves the modal depth bounds for all concepts, object constants, and feature constants occurring in
any multi-step tableau expansion of `embedABox A`, together with containment of every tableau
expansion inside the finite `tableauUniverse A` built in `Papers.arxiv_2307_09561.DepthBound`.

## Main declarations

- `tableauExpansion_subset_tableauUniverse`: every tableau expansion `A'` of `embedABox A` is a
  subset of `tableauUniverse A`.
- `occurringConcepts_subset_conceptUniverse_of_expansion`,
  `occurringObjs_subset_objUniverse_of_expansion`,
  `occurringFeats_subset_featUniverse_of_expansion`: finite enclosure of occurring concepts and
  tableau constants.
- `boxDepth_le_of_mem_occurringConcepts`, `diaDepth_le_of_mem_occurringConcepts`,
  `diaDepth_obj_ge_of_mem_occurringObjs`, `boxDepth_obj_le_of_mem_occurringObjs`,
  `boxDepth_feat_ge_of_mem_occurringFeats`, `diaDepth_feat_le_of_mem_occurringFeats`: modal depth
  bounds on concepts and constants occurring in any tableau expansion.
- `occurringRBoxes_subset_of_expansion`, `occurringRDias_subset_of_expansion`: role-set
  preservation under tableau expansion.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v1`), Section 4.1: Lemma 1
  (`\label{lem:depth}`, `\eqref{eq:IH 1}`–`\eqref{eq:IH 3}`, lines 815–886).

## Formalization Notes

- Proof-level note (no statement change): in the proof of Lemma 1 (`\label{lem:depth}`,
  `samplepaper.tex` lines 882–884), line 882 writes $\Diamond_{\mathcal{D}}(x_C) =
  -\Diamond_{\mathcal{D}}(C)$ (whereas Definition 2 at line 701 defines
  $\Diamond_{\mathcal{D}}(x_C) = 0$) and line 883 writes a sign slip on $\Box_{\mathcal{D}}(x_C)$.
  Tracking exact option-valued depth debts (`boxDebt?`, `diaDebt?`) on constants rooted at
  classifying individuals proves all six inequalities of Lemma 1 unconditionally.
-/

namespace Papers.arxiv_2307_09561

public section

section DebtHelpers

variable {OBJ FEAT RBox RDia ConceptName : Type*}

private def TableauObj.boxDebt? : TableauObj OBJ RBox RDia ConceptName → Option ℤ
  | .inl C => some C.boxDepth
  | .inr (.orig _) => none
  | .inr (.diaBlackClass _ C) => some ((C.boxDepth : ℤ) - 1)
  | .inr (.diaBlack _ b) => (TableauObj.boxDebt? (.inr b)).map (· - 1)
  | .inr (.dia _ b) => TableauObj.boxDebt? (.inr b)

private lemma TableauObj.orig_eq (a : OBJ) :
    (TableauObj.orig a : TableauObj OBJ RBox RDia ConceptName) = .inr (.orig a) := rfl

private lemma TableauObj.classObj_eq (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.classObj C : TableauObj OBJ RBox RDia ConceptName) = .inl C := rfl

private lemma TableauObj.dia_inl_eq (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.dia r (.inl C) : TableauObj OBJ RBox RDia ConceptName) = .inl (.dia r C) := rfl

private lemma TableauObj.dia_inr_eq (r : RDia) (b : NonClassObj OBJ RBox RDia ConceptName) :
    (TableauObj.dia r (.inr b) : TableauObj OBJ RBox RDia ConceptName) = .inr (.dia r b) := rfl

private lemma TableauObj.diaBlack_inl_eq (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.diaBlack r (.inl C) : TableauObj OBJ RBox RDia ConceptName) =
      .inr (.diaBlackClass r C) := rfl

private lemma TableauObj.diaBlack_inr_eq (r : RBox) (b : NonClassObj OBJ RBox RDia ConceptName) :
    (TableauObj.diaBlack r (.inr b) : TableauObj OBJ RBox RDia ConceptName) =
      .inr (.diaBlack r b) := rfl

private lemma TableauObj.boxDebt?_orig (a : OBJ) :
    (TableauObj.orig a : TableauObj OBJ RBox RDia ConceptName).boxDebt? = none := by
  simp only [TableauObj.orig_eq, TableauObj.boxDebt?]

private lemma TableauObj.boxDebt?_classObj (C : LEConcept RBox RDia ConceptName) :
    (TableauObj.classObj C : TableauObj OBJ RBox RDia ConceptName).boxDebt? =
      some C.boxDepth := by
  simp [TableauObj.classObj_eq, TableauObj.boxDebt?]

private lemma TableauObj.boxDebt?_dia (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.dia r).boxDebt? = b.boxDebt? := by
  rcases b with C | b <;>
    simp [TableauObj.dia_inl_eq, TableauObj.dia_inr_eq, TableauObj.boxDebt?]

private lemma TableauObj.boxDebt?_diaBlack (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName) :
    (b.diaBlack r).boxDebt? = b.boxDebt?.map (· - 1) := by
  rcases b with C | b <;>
    simp [TableauObj.diaBlack_inl_eq, TableauObj.diaBlack_inr_eq, TableauObj.boxDebt?]

private def TableauFeat.diaDebt? : TableauFeat FEAT RBox RDia ConceptName → Option ℤ
  | .inl C => some C.diaDepth
  | .inr (.orig _) => none
  | .inr (.boxBlackClass _ C) => some ((C.diaDepth : ℤ) - 1)
  | .inr (.boxBlack _ y) => (TableauFeat.diaDebt? (.inr y)).map (· - 1)
  | .inr (.box _ y) => TableauFeat.diaDebt? (.inr y)

private lemma TableauFeat.orig_eq (y : FEAT) :
    (TableauFeat.orig y : TableauFeat FEAT RBox RDia ConceptName) = .inr (.orig y) := rfl

private lemma TableauFeat.classFeat_eq (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.classFeat C : TableauFeat FEAT RBox RDia ConceptName) = .inl C := rfl

private lemma TableauFeat.box_inl_eq (r : RBox) (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.box r (.inl C) : TableauFeat FEAT RBox RDia ConceptName) = .inl (.box r C) := rfl

private lemma TableauFeat.box_inr_eq (r : RBox) (y : NonClassFeat FEAT RBox RDia ConceptName) :
    (TableauFeat.box r (.inr y) : TableauFeat FEAT RBox RDia ConceptName) = .inr (.box r y) := rfl

private lemma TableauFeat.boxBlack_inl_eq (r : RDia) (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.boxBlack r (.inl C) : TableauFeat FEAT RBox RDia ConceptName) =
      .inr (.boxBlackClass r C) := rfl

private lemma TableauFeat.boxBlack_inr_eq (r : RDia) (y : NonClassFeat FEAT RBox RDia ConceptName) :
    (TableauFeat.boxBlack r (.inr y) : TableauFeat FEAT RBox RDia ConceptName) =
      .inr (.boxBlack r y) := rfl

private lemma TableauFeat.diaDebt?_orig (y : FEAT) :
    (TableauFeat.orig y : TableauFeat FEAT RBox RDia ConceptName).diaDebt? = none := by
  simp [TableauFeat.orig_eq, TableauFeat.diaDebt?]

private lemma TableauFeat.diaDebt?_classFeat (C : LEConcept RBox RDia ConceptName) :
    (TableauFeat.classFeat C : TableauFeat FEAT RBox RDia ConceptName).diaDebt? =
      some C.diaDepth := by
  simp [TableauFeat.classFeat_eq, TableauFeat.diaDebt?]

private lemma TableauFeat.diaDebt?_box (r : RBox) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.box r).diaDebt? = y.diaDebt? := by
  rcases y with C | y <;>
    simp [TableauFeat.box_inl_eq, TableauFeat.box_inr_eq, TableauFeat.diaDebt?]

private lemma TableauFeat.diaDebt?_boxBlack (r : RDia)
    (y : TableauFeat FEAT RBox RDia ConceptName) :
    (y.boxBlack r).diaDebt? = y.diaDebt?.map (· - 1) := by
  rcases y with C | y <;>
    simp [TableauFeat.boxBlack_inl_eq, TableauFeat.boxBlack_inr_eq, TableauFeat.diaDebt?]

end DebtHelpers

section DepthInvariantProofs

variable {OBJ FEAT RBox RDia ConceptName : Type*}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

private structure DepthInvariant (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) : Prop where
  subset_univ : A' ⊆ tableauUniverse A
  incRel_ok : ∀ b y, LEAssertion.pos (.rel (.incRel b y)) ∈ A' →
    b.boxDepth - y.boxDepth ≤ (A.boxDepth : ℤ) + 1 ∧
    y.diaDepth - b.diaDepth ≤ (A.diaDepth : ℤ) + 1 ∧
    (∀ d, b.boxDebt? = some d → 0 ≤ y.boxDepth + d) ∧
    (∀ d, y.diaDebt? = some d → 0 ≤ b.diaDepth + d)
  boxRel_ok : ∀ b r y, LEAssertion.pos (.rel (.boxRel b r y)) ∈ A' →
    b.boxDepth + 1 - y.boxDepth ≤ (A.boxDepth : ℤ) + 1 ∧
    y.diaDepth - b.diaDepth ≤ (A.diaDepth : ℤ) + 1 ∧
    (∀ d, b.boxDebt? = some d → 1 ≤ y.boxDepth + d) ∧
    (∀ d, y.diaDebt? = some d → 0 ≤ b.diaDepth + d)
  diaRel_ok : ∀ y r b, LEAssertion.pos (.rel (.diaRel y r b)) ∈ A' →
    b.boxDepth - y.boxDepth ≤ (A.boxDepth : ℤ) + 1 ∧
    y.diaDepth + 1 - b.diaDepth ≤ (A.diaDepth : ℤ) + 1 ∧
    (∀ d, b.boxDebt? = some d → 0 ≤ y.boxDepth + d) ∧
    (∀ d, y.diaDebt? = some d → 1 ≤ b.diaDepth + d)
  objMem_ok : ∀ b C, LEAssertion.pos (.objMem b C) ∈ A' →
    b.boxDepth + (C.boxDepth : ℤ) ≤ (A.boxDepth : ℤ) + 1 ∧
    0 ≤ b.diaDepth + (C.diaDepth : ℤ) ∧
    (∀ d, b.boxDebt? = some d → (C.boxDepth : ℤ) ≤ d)
  featMem_ok : ∀ y C, LEAssertion.pos (.featMem y C) ∈ A' →
    0 ≤ y.boxDepth + (C.boxDepth : ℤ) ∧
    y.diaDepth + (C.diaDepth : ℤ) ≤ (A.diaDepth : ℤ) + 1 ∧
    (∀ d, y.diaDebt? = some d → (C.diaDepth : ℤ) ≤ d)

private lemma depthInvariant_embedABox (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    DepthInvariant A (embedABox A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := mem_embedABox_iff.1 hψ
    rw [mem_tableauUniverse_iff]
    rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
    · cases β with
      | boxRel a r x =>
        exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
          ⟨_, hφ, by simp⟩,
          orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩⟩
      | diaRel x r a =>
        exact ⟨orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩,
          ⟨_, hφ, by simp⟩,
          orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩⟩
      | incRel a x =>
        exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
          orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩⟩
    · exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
        occurringConcepts_subset_conceptUniverse A
          (LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inl ⟨a, hφ⟩⟩)⟩
    · exact ⟨orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩,
        occurringConcepts_subset_conceptUniverse A
          (LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inr (.inl ⟨x, hφ⟩)⟩)⟩
    · cases β with
      | boxRel a r x =>
        exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
          ⟨_, hφ, by simp⟩,
          orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩⟩
      | diaRel x r a =>
        exact ⟨orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩,
          ⟨_, hφ, by simp⟩,
          orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩⟩
      | incRel a x =>
        exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
          orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩⟩
    · exact ⟨orig_mem_objUniverse_of_mem_occurringObjs ⟨_, hφ, by simp⟩,
        occurringConcepts_subset_conceptUniverse A
          (LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inr (.inr (.inl ⟨a, hφ⟩))⟩)⟩
    · exact ⟨orig_mem_featUniverse_of_mem_occurringFeats ⟨_, hφ, by simp⟩,
        occurringConcepts_subset_conceptUniverse A
          (LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inr (.inr (.inr ⟨x, hφ⟩))⟩)⟩
  · intro b y h
    obtain ⟨φ, _, heq⟩ := mem_embedABox_iff.1 h
    rcases φ with (⟨⟨_⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases heq
    simp only [TableauObj.boxDepth_orig, TableauFeat.boxDepth_orig, TableauObj.diaDepth_orig,
      TableauFeat.diaDepth_orig, TableauObj.boxDebt?_orig, TableauFeat.diaDebt?_orig]
    refine ⟨by omega, by omega, (fun _ hd ↦ by cases hd), (fun _ hd ↦ by cases hd)⟩
  · intro b r y h
    obtain ⟨φ, _, heq⟩ := mem_embedABox_iff.1 h
    rcases φ with (⟨⟨_⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases heq
    simp only [TableauObj.boxDepth_orig, TableauFeat.boxDepth_orig, TableauObj.diaDepth_orig,
      TableauFeat.diaDepth_orig, TableauObj.boxDebt?_orig, TableauFeat.diaDebt?_orig]
    refine ⟨by omega, by omega, (fun _ hd ↦ by cases hd), (fun _ hd ↦ by cases hd)⟩
  · intro y r b h
    obtain ⟨φ, _, heq⟩ := mem_embedABox_iff.1 h
    rcases φ with (⟨⟨_⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases heq
    simp only [TableauObj.boxDepth_orig, TableauFeat.boxDepth_orig, TableauObj.diaDepth_orig,
      TableauFeat.diaDepth_orig, TableauObj.boxDebt?_orig, TableauFeat.diaDebt?_orig]
    refine ⟨by omega, by omega, (fun _ hd ↦ by cases hd), (fun _ hd ↦ by cases hd)⟩
  · intro b C h
    obtain ⟨φ, hφ, heq⟩ := mem_embedABox_iff.1 h
    rcases φ with (⟨_⟩ | ⟨a, _⟩ | ⟨_, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases heq
    have hocc : C ∈ A.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inl ⟨a, hφ⟩⟩
    have hbd := LEConcept.boxDepth_le_abox hocc
    simp only [TableauObj.boxDepth_orig, TableauObj.diaDepth_orig, TableauObj.boxDebt?_orig]
    exact ⟨by omega, by omega, fun _ hd ↦ by cases hd⟩
  · intro y C h
    obtain ⟨φ, hφ, heq⟩ := mem_embedABox_iff.1 h
    rcases φ with (⟨_⟩ | ⟨_, _⟩ | ⟨x, _⟩) | (⟨_⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> cases heq
    have hocc : C ∈ A.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2 ⟨C, by simp, .inr (.inl ⟨x, hφ⟩)⟩
    have hdd := LEConcept.diaDepth_le_abox hocc
    simp only [TableauFeat.boxDepth_orig, TableauFeat.diaDepth_orig, TableauFeat.diaDebt?_orig]
    exact ⟨by omega, by omega, fun _ hd ↦ by cases hd⟩

private lemma depthInvariant_step {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hinv : DepthInvariant A A') (hrule : TableauRuleApplies A' added) :
    DepthInvariant A (A' ∪ added) := by
  have hsubU := hinv.subset_univ
  cases hrule with
  | create C hC =>
    have hCU : C ∈ conceptUniverse A := occurringConcepts_subset_of_subset_tableauUniverse hsubU hC
    have hbd := boxDepth_le_of_mem_conceptUniverse hCU
    have hdd := diaDepth_le_of_mem_conceptUniverse hCU
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h), fun b₀ C₀ h ↦ ?_, fun y₀ C₀ h ↦ ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tableauUniverse_iff,
        assertionInUniverse_pos_objMem, assertionInUniverse_pos_featMem]
      exact ⟨⟨classObj_mem_objUniverse hCU, hCU⟩, ⟨classFeat_mem_featUniverse hCU, hCU⟩⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact hinv.objMem_ok _ _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.objMem.injEq, reduceCtorEq, or_false] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [TableauObj.boxDepth_classObj, TableauObj.diaDepth_classObj,
          TableauObj.boxDebt?_classObj]
        exact ⟨by omega, by omega, fun d hd ↦ by cases hd; omega⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact hinv.featMem_ok _ _ h
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.featMem.injEq, reduceCtorEq, false_or] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [TableauFeat.boxDepth_classFeat, TableauFeat.diaDepth_classFeat,
          TableauFeat.diaDebt?_classFeat]
        exact ⟨by omega, by omega, fun d hd ↦ by cases hd; omega⟩
  | basicI b y C hb hy =>
    have hbU := (mem_tableauUniverse_iff.1 (hsubU hb)).1
    have hyU := (mem_tableauUniverse_iff.1 (hsubU hy)).1
    have hbo := hinv.objMem_ok b C hb
    have hyf := hinv.featMem_ok y C hy
    refine ⟨Finset.union_subset hsubU ?_, fun b₀ y₀ h ↦ ?_,
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using ⟨hbU, hyU⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact hinv.incRel_ok _ _ h
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.incRel.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by omega, by omega, fun d hd ↦ by have := hbo.2.2 d hd; omega,
          fun d hd ↦ by have := hyf.2.2 d hd; omega⟩
  | andObj b C₁ C₂ h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hbo := hinv.objMem_ok b (.and C₁ C₂) h
    simp only [LEConcept.boxDepth_and, LEConcept.diaDepth_and] at hbo
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h), fun b₀ C₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tableauUniverse_iff,
        assertionInUniverse_pos_objMem]
      exact ⟨⟨hU.1, mem_conceptUniverse_of_mem_subformulas hU.2 (by simp)⟩,
        ⟨hU.1, mem_conceptUniverse_of_mem_subformulas hU.2 (by simp)⟩⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.objMem_ok _ _ h₀
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.objMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by omega, by omega, fun d hd ↦ by have := hbo.2.2 d hd; omega⟩
  | orFeat y C₁ C₂ h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hyf := hinv.featMem_ok y (.or C₁ C₂) h
    simp only [LEConcept.boxDepth_or, LEConcept.diaDepth_or] at hyf
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h), fun y₀ C₀ h₀ ↦ ?_⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tableauUniverse_iff,
        assertionInUniverse_pos_featMem]
      exact ⟨⟨hU.1, mem_conceptUniverse_of_mem_subformulas hU.2 (by simp)⟩,
        ⟨hU.1, mem_conceptUniverse_of_mem_subformulas hU.2 (by simp)⟩⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.featMem_ok _ _ h₀
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.featMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by omega, by omega, fun d hd ↦ by have := hyf.2.2 d hd; omega⟩
  | compatBoxFeat b r y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hyU := of_box_mem_featUniverse hU.2
    have hinc := hinv.incRel_ok b (y.box r) h
    simp only [TableauFeat.boxDepth_box, TableauFeat.diaDepth_box,
      TableauFeat.diaDebt?_box] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun b₀ r₀ y₀ h₀ ↦ ?_, fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hU.1, LEABox.mem_occurringRBoxes_iff.1 hyU.2, hyU.1⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.boxRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.boxRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, fun d hd ↦ by have := hinc.2.2.1 d hd; omega, hinc.2.2.2⟩
  | compatDiaFeat b r y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hyU := of_boxBlack_mem_featUniverse hU.2
    have hinc := hinv.incRel_ok b (y.boxBlack r) h
    simp only [TableauFeat.boxDepth_boxBlack, TableauFeat.diaDepth_boxBlack,
      TableauFeat.diaDebt?_boxBlack] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h), fun y₀ r₀ b₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hyU.1, LEABox.mem_occurringRDias_iff.1 hyU.2, hU.1⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.diaRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.diaRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨hinc.1, by omega, hinc.2.2.1, fun d hd ↦ by
          have := hinc.2.2.2 (d - 1) (by simp [hd]); omega⟩
  | boxRule b r C y hb hy =>
    have hbU := mem_tableauUniverse_iff.1 (hsubU hb)
    have hyU := mem_tableauUniverse_iff.1 (hsubU hy)
    have hr : r ∈ A.occurringRBoxes := rBoxes_subset_of_mem_conceptUniverse hbU.2 (by simp)
    have hbo := hinv.objMem_ok b (.box r C) hb
    have hyf := hinv.featMem_ok y C hy
    simp only [LEConcept.boxDepth_box, LEConcept.diaDepth_box] at hbo
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun b₀ r₀ y₀ h₀ ↦ ?_, fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hbU.1, LEABox.mem_occurringRBoxes_iff.1 hr, hyU.1⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.boxRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.boxRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, fun d hd ↦ by have := hbo.2.2 d hd; omega,
          fun d hd ↦ by have := hyf.2.2 d hd; omega⟩
  | diaRule y r C b hy hb =>
    have hyU := mem_tableauUniverse_iff.1 (hsubU hy)
    have hbU := mem_tableauUniverse_iff.1 (hsubU hb)
    have hr : r ∈ A.occurringRDias := rDias_subset_of_mem_conceptUniverse hyU.2 (by simp)
    have hyf := hinv.featMem_ok y (.dia r C) hy
    have hbo := hinv.objMem_ok b C hb
    simp only [LEConcept.boxDepth_dia, LEConcept.diaDepth_dia] at hyf
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h), fun y₀ r₀ b₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hyU.1, LEABox.mem_occurringRDias_iff.1 hr, hbU.1⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.diaRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.diaRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, fun d hd ↦ by have := hbo.2.2 d hd; omega,
          fun d hd ↦ by have := hyf.2.2 d hd; omega⟩
  | compatDiaObj r b y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hbU := of_dia_mem_objUniverse hU.1
    have hinc := hinv.incRel_ok (b.dia r) y h
    simp only [TableauObj.boxDepth_dia, TableauObj.diaDepth_dia, TableauObj.boxDebt?_dia] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h), fun y₀ r₀ b₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hU.2, LEABox.mem_occurringRDias_iff.1 hbU.2, hbU.1⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.diaRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.diaRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨hinc.1, by omega, hinc.2.2.1, fun d hd ↦ by have := hinc.2.2.2 d hd; omega⟩
  | compatBoxObj r b y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hbU := of_diaBlack_mem_objUniverse hU.1
    have hinc := hinv.incRel_ok (b.diaBlack r) y h
    simp only [TableauObj.boxDepth_diaBlack, TableauObj.diaDepth_diaBlack,
      TableauObj.boxDebt?_diaBlack] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun b₀ r₀ y₀ h₀ ↦ ?_, fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using
        ⟨hbU.1, LEABox.mem_occurringRBoxes_iff.1 hbU.2, hU.2⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.boxRel_ok _ _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.rel.injEq,
          LERelTerm.boxRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl, rfl⟩
        exact ⟨by omega, hinc.2.1, fun d hd ↦ by
          have := hinc.2.2.1 (d - 1) (by simp [hd]); omega, hinc.2.2.2⟩
  | andObjInv b C₁ C₂ h1 h2 hocc =>
    have hbU := (mem_tableauUniverse_iff.1 (hsubU h1)).1
    have hCU := occurringConcepts_subset_of_subset_tableauUniverse hsubU hocc
    have ho1 := hinv.objMem_ok b C₁ h1
    have ho2 := hinv.objMem_ok b C₂ h2
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h), fun b₀ C₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using ⟨hbU, hCU⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.objMem_ok _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.objMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩
        simp only [LEConcept.boxDepth_and, LEConcept.diaDepth_and]
        exact ⟨by omega, by omega, fun d hd ↦ by
          have := ho1.2.2 d hd; have := ho2.2.2 d hd; omega⟩
  | orFeatInv y C₁ C₂ h1 h2 hocc =>
    have hyU := (mem_tableauUniverse_iff.1 (hsubU h1)).1
    have hCU := occurringConcepts_subset_of_subset_tableauUniverse hsubU hocc
    have hf1 := hinv.featMem_ok y C₁ h1
    have hf2 := hinv.featMem_ok y C₂ h2
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h), fun y₀ C₀ h₀ ↦ ?_⟩
    · simpa [mem_tableauUniverse_iff] using ⟨hyU, hCU⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.featMem_ok _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.featMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩
        simp only [LEConcept.boxDepth_or, LEConcept.diaDepth_or]
        exact ⟨by omega, by omega, fun d hd ↦ by
          have := hf1.2.2 d hd; have := hf2.2.2 d hd; omega⟩
  | adjBox b r y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hbx := hinv.boxRel_ok b r y h
    have hybd : -(A.boxDepth : ℤ) - 1 ≤ (y.box r).boxDepth := by
      have hb_bd := boxDepth_le_of_mem_objUniverse hU.1
      have h_bnonneg := b.boxDepth_nonneg
      simp only [TableauFeat.boxDepth_box]
      omega
    have hbdd : (b.diaBlack r).boxDepth ≤ (A.boxDepth : ℤ) + 1 := by
      have hy_bd := boxDepth_ge_of_mem_featUniverse hU.2.2
      have h_ynonpos := y.boxDepth_nonpos
      simp only [TableauObj.boxDepth_diaBlack]
      omega
    refine ⟨Finset.union_subset hsubU ?_, fun b₀ y₀ h₀ ↦ ?_,
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tableauUniverse_iff,
        assertionInUniverse_pos_incRel]
      exact ⟨⟨mem_objUniverse_diaBlack hU.1 hU.2.1 hbdd, hU.2.2⟩,
        ⟨hU.1, mem_featUniverse_box hU.2.2 hU.2.1 hybd⟩⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.incRel_ok _ _ h₀
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [TableauObj.boxDepth_diaBlack, TableauObj.diaDepth_diaBlack,
            TableauObj.boxDebt?_diaBlack, Option.map_eq_some_iff]
          exact ⟨by omega, by omega, fun d ⟨d₀, hd₀, heq⟩ ↦ by
            have := hbx.2.2.1 d₀ hd₀; omega, hbx.2.2.2⟩
        · simp only [TableauFeat.boxDepth_box, TableauFeat.diaDepth_box,
            TableauFeat.diaDebt?_box]
          exact ⟨by omega, by omega, fun d hd ↦ by have := hbx.2.2.1 d hd; omega, hbx.2.2.2⟩
  | adjDia y r b h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hyd := hinv.diaRel_ok y r b h
    have hbdd : -(A.diaDepth : ℤ) - 1 ≤ (b.dia r).diaDepth := by
      have hy_dd := diaDepth_le_of_mem_featUniverse hU.1
      have h_ynonneg := y.diaDepth_nonneg
      simp only [TableauObj.diaDepth_dia]
      omega
    have hydd : (y.boxBlack r).diaDepth ≤ (A.diaDepth : ℤ) + 1 := by
      have hb_dd := diaDepth_ge_of_mem_objUniverse hU.2.2
      have h_bnonpos := b.diaDepth_nonpos
      simp only [TableauFeat.diaDepth_boxBlack]
      omega
    refine ⟨Finset.union_subset hsubU ?_, fun b₀ y₀ h₀ ↦ ?_,
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_tableauUniverse_iff,
        assertionInUniverse_pos_incRel]
      exact ⟨⟨mem_objUniverse_dia hU.2.2 hU.2.1 hbdd, hU.1⟩,
        ⟨hU.2.2, mem_featUniverse_boxBlack hU.1 hU.2.1 hydd⟩⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.incRel_ok _ _ h₀
      · simp only [Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
          LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [TableauObj.boxDepth_dia, TableauObj.diaDepth_dia, TableauObj.boxDebt?_dia]
          exact ⟨by omega, by omega, hyd.2.2.1, fun d hd ↦ by
            have := hyd.2.2.2 d hd; omega⟩
        · simp only [TableauFeat.boxDepth_boxBlack, TableauFeat.diaDepth_boxBlack,
            TableauFeat.diaDebt?_boxBlack, Option.map_eq_some_iff]
          exact ⟨by omega, by omega, hyd.2.2.1, fun d ⟨d₀, hd₀, heq⟩ ↦ by
            have := hyd.2.2.2 d₀ hd₀; omega⟩
  | negObj b C h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    simpa [mem_tableauUniverse_iff] using
      ⟨hU.1, classFeat_mem_featUniverse hU.2⟩
  | negFeat y C h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h),
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    simpa [mem_tableauUniverse_iff] using
      ⟨classObj_mem_objUniverse hU.2, hU.1⟩
  | appendFeat b C h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hCU : C ∈ conceptUniverse A := classFeat_mem_featUniverse_iff.1 hU.2
    have hinc := hinv.incRel_ok b (.classFeat C) h
    simp only [TableauFeat.boxDepth_classFeat, TableauFeat.diaDepth_classFeat,
      TableauFeat.diaDebt?_classFeat] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h), fun b₀ C₀ h₀ ↦ ?_,
      fun _ _ h ↦ hinv.featMem_ok _ _ (by simpa using h)⟩
    · simpa [mem_tableauUniverse_iff] using ⟨hU.1, hCU⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.objMem_ok _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.objMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩
        exact ⟨by omega, hinc.2.2.2 C₀.diaDepth rfl, fun d hd ↦ by
          have := hinc.2.2.1 d hd; omega⟩
  | appendObj C y h =>
    have hU := mem_tableauUniverse_iff.1 (hsubU h)
    have hCU : C ∈ conceptUniverse A := classObj_mem_objUniverse_iff.1 hU.1
    have hinc := hinv.incRel_ok (.classObj C) y h
    simp only [TableauObj.boxDepth_classObj, TableauObj.diaDepth_classObj,
      TableauObj.boxDebt?_classObj] at hinc
    refine ⟨Finset.union_subset hsubU ?_, fun _ _ h ↦ hinv.incRel_ok _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.boxRel_ok _ _ _ (by simpa using h),
      fun _ _ _ h ↦ hinv.diaRel_ok _ _ _ (by simpa using h),
      fun _ _ h ↦ hinv.objMem_ok _ _ (by simpa using h), fun y₀ C₀ h₀ ↦ ?_⟩
    · simpa [mem_tableauUniverse_iff] using ⟨hU.2, hCU⟩
    · rcases Finset.mem_union.1 h₀ with h₀ | h₀
      · exact hinv.featMem_ok _ _ h₀
      · simp only [Finset.mem_singleton, LEAssertion.pos.injEq, LEPosAssertion.featMem.injEq] at h₀
        rcases h₀ with ⟨rfl, rfl⟩
        exact ⟨hinc.2.2.1 C₀.boxDepth rfl, by omega, fun d hd ↦ by
          have := hinc.2.2.2 d hd; omega⟩

private lemma depthInvariant_expansion {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : DepthInvariant A A' := by
  induction hexp with
  | refl => exact depthInvariant_embedABox A
  | tail _ hstep ih =>
    obtain ⟨added, hrule, rfl⟩ := hstep
    exact depthInvariant_step ih hrule

/-- Every tableau expansion of `embedABox A` is contained in the finite `tableauUniverse A`. -/
theorem tableauExpansion_subset_tableauUniverse {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A' ⊆ tableauUniverse A :=
  (depthInvariant_expansion hexp).subset_univ

/-- Every concept occurring in a tableau expansion `A'` belongs to `conceptUniverse A`. -/
theorem occurringConcepts_subset_conceptUniverse_of_expansion
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A'.occurringConcepts ⊆ conceptUniverse A :=
  occurringConcepts_subset_of_subset_tableauUniverse (tableauExpansion_subset_tableauUniverse hexp)

/-- Every object constant occurring in a tableau expansion `A'` belongs to `objUniverse A`. -/
theorem occurringObjs_subset_objUniverse_of_expansion
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A'.occurringObjs ⊆ objUniverse A := by
  intro b hb
  rw [LEABox.mem_occurringObjs_iff] at hb
  obtain ⟨ψ, hψ, hbψ⟩ := hb
  have hU := mem_tableauUniverse_iff.1 (tableauExpansion_subset_tableauUniverse hexp hψ)
  rcases ψ with (⟨β⟩ | ⟨b₀, C⟩ | ⟨y₀, C⟩) | (⟨β⟩ | ⟨b₀, C⟩ | ⟨y₀, C⟩)
  · cases β with
    | boxRel b₀ _ _ =>
      simp only [LEAssertion.objs_pos_boxRel, Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
    | diaRel _ _ b₀ =>
      simp only [LEAssertion.objs_pos_diaRel, Finset.mem_singleton] at hbψ; subst hbψ; exact hU.2.2
    | incRel b₀ _ =>
      simp only [LEAssertion.objs_pos_incRel, Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
  · simp only [LEAssertion.objs_pos_objMem, Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
  · simp only [LEAssertion.objs_pos_featMem, Finset.notMem_empty] at hbψ
  · cases β with
    | boxRel b₀ _ _ =>
      simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_boxRel,
        Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
    | diaRel _ _ b₀ =>
      simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_diaRel,
        Finset.mem_singleton] at hbψ; subst hbψ; exact hU.2.2
    | incRel b₀ _ =>
      simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_incRel,
        Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
  · simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_objMem,
      Finset.mem_singleton] at hbψ; subst hbψ; exact hU.1
  · simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_featMem, Finset.notMem_empty] at hbψ

/-- Every feature constant occurring in a tableau expansion `A'` belongs to `featUniverse A`. -/
theorem occurringFeats_subset_featUniverse_of_expansion
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A'.occurringFeats ⊆ featUniverse A := by
  intro y hy
  rw [LEABox.mem_occurringFeats_iff] at hy
  obtain ⟨ψ, hψ, hyψ⟩ := hy
  have hU := mem_tableauUniverse_iff.1 (tableauExpansion_subset_tableauUniverse hexp hψ)
  rcases ψ with (⟨β⟩ | ⟨b₀, C⟩ | ⟨y₀, C⟩) | (⟨β⟩ | ⟨b₀, C⟩ | ⟨y₀, C⟩)
  · cases β with
    | boxRel _ _ y₀ =>
      simp only [LEAssertion.feats_pos_boxRel, Finset.mem_singleton] at hyψ; subst hyψ; exact hU.2.2
    | diaRel y₀ _ _ =>
      simp only [LEAssertion.feats_pos_diaRel, Finset.mem_singleton] at hyψ; subst hyψ; exact hU.1
    | incRel _ y₀ =>
      simp only [LEAssertion.feats_pos_incRel, Finset.mem_singleton] at hyψ; subst hyψ; exact hU.2
  · simp only [LEAssertion.feats_pos_objMem, Finset.notMem_empty] at hyψ
  · simp only [LEAssertion.feats_pos_featMem, Finset.mem_singleton] at hyψ; subst hyψ; exact hU.1
  · cases β with
    | boxRel _ _ y₀ =>
      simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_boxRel,
        Finset.mem_singleton] at hyψ; subst hyψ; exact hU.2.2
    | diaRel y₀ _ _ =>
      simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_diaRel,
        Finset.mem_singleton] at hyψ; subst hyψ; exact hU.1
    | incRel _ y₀ =>
      simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_incRel,
        Finset.mem_singleton] at hyψ; subst hyψ; exact hU.2
  · simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_objMem, Finset.notMem_empty] at hyψ
  · simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_featMem,
      Finset.mem_singleton] at hyψ; subst hyψ; exact hU.1

/-- Every concept occurring in a tableau expansion of `embedABox A` has $\Box$-depth at most
`A.boxDepth + 1`. -/
theorem boxDepth_le_of_mem_occurringConcepts {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) : C.boxDepth ≤ A.boxDepth + 1 :=
  boxDepth_le_of_mem_conceptUniverse (occurringConcepts_subset_conceptUniverse_of_expansion hexp hC)

/-- Every concept occurring in a tableau expansion of `embedABox A` has $\Diamond$-depth at most
`A.diaDepth + 1`. -/
theorem diaDepth_le_of_mem_occurringConcepts {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) : C.diaDepth ≤ A.diaDepth + 1 :=
  diaDepth_le_of_mem_conceptUniverse (occurringConcepts_subset_conceptUniverse_of_expansion hexp hC)

/-- Every object constant occurring in a tableau expansion of `embedABox A` has $\Diamond$-depth
at least `-A.diaDepth - 1`. -/
theorem diaDepth_obj_ge_of_mem_occurringObjs {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {b : TableauObj OBJ RBox RDia ConceptName}
    (hb : b ∈ A'.occurringObjs) : -(A.diaDepth : ℤ) - 1 ≤ b.diaDepth :=
  diaDepth_ge_of_mem_objUniverse (occurringObjs_subset_objUniverse_of_expansion hexp hb)

/-- Every object constant occurring in a tableau expansion of `embedABox A` has $\Box$-depth at
most `A.boxDepth + 1`. -/
theorem boxDepth_obj_le_of_mem_occurringObjs {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {b : TableauObj OBJ RBox RDia ConceptName}
    (hb : b ∈ A'.occurringObjs) : b.boxDepth ≤ (A.boxDepth : ℤ) + 1 :=
  boxDepth_le_of_mem_objUniverse (occurringObjs_subset_objUniverse_of_expansion hexp hb)

/-- Every feature constant occurring in a tableau expansion of `embedABox A` has $\Box$-depth at
least `-A.boxDepth - 1`. -/
theorem boxDepth_feat_ge_of_mem_occurringFeats {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {y : TableauFeat FEAT RBox RDia ConceptName}
    (hy : y ∈ A'.occurringFeats) : -(A.boxDepth : ℤ) - 1 ≤ y.boxDepth :=
  boxDepth_ge_of_mem_featUniverse (occurringFeats_subset_featUniverse_of_expansion hexp hy)

/-- Every feature constant occurring in a tableau expansion of `embedABox A` has $\Diamond$-depth
at most `A.diaDepth + 1`. -/
theorem diaDepth_feat_le_of_mem_occurringFeats {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') {y : TableauFeat FEAT RBox RDia ConceptName}
    (hy : y ∈ A'.occurringFeats) : y.diaDepth ≤ (A.diaDepth : ℤ) + 1 :=
  diaDepth_le_of_mem_featUniverse (occurringFeats_subset_featUniverse_of_expansion hexp hy)

/-- All box role names occurring in a tableau expansion already occur in `A`. -/
theorem occurringRBoxes_subset_of_expansion {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A'.occurringRBoxes ⊆ A.occurringRBoxes := by
  intro r hr
  rw [LEABox.mem_occurringRBoxes_iff] at hr
  obtain ⟨ψ, hψ, hrψ⟩ := hr
  have hU := mem_tableauUniverse_iff.1 (tableauExpansion_subset_tableauUniverse hexp hψ)
  rcases ψ with (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩) | (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩)
  · cases β with
    | boxRel _ r₀ _ =>
      simp only [LEAssertion.rBoxes_pos_boxRel, Finset.mem_singleton] at hrψ; subst hrψ
      exact LEABox.mem_occurringRBoxes_iff.2 hU.2.1
    | diaRel _ _ _ =>
      simp only [LEAssertion.rBoxes_pos_diaRel, Finset.notMem_empty] at hrψ
    | incRel _ _ =>
      simp only [LEAssertion.rBoxes_pos_incRel, Finset.notMem_empty] at hrψ
  · exact rBoxes_subset_of_mem_conceptUniverse hU.2 hrψ
  · exact rBoxes_subset_of_mem_conceptUniverse hU.2 hrψ
  · cases β with
    | boxRel _ r₀ _ =>
      simp only [LEAssertion.rBoxes_neg, LEAssertion.rBoxes_pos_boxRel,
        Finset.mem_singleton] at hrψ; subst hrψ
      exact LEABox.mem_occurringRBoxes_iff.2 hU.2.1
    | diaRel _ _ _ =>
      simp only [LEAssertion.rBoxes_neg, LEAssertion.rBoxes_pos_diaRel,
        Finset.notMem_empty] at hrψ
    | incRel _ _ =>
      simp only [LEAssertion.rBoxes_neg, LEAssertion.rBoxes_pos_incRel,
        Finset.notMem_empty] at hrψ
  · exact rBoxes_subset_of_mem_conceptUniverse hU.2 hrψ
  · exact rBoxes_subset_of_mem_conceptUniverse hU.2 hrψ

/-- All diamond role names occurring in a tableau expansion already occur in `A`. -/
theorem occurringRDias_subset_of_expansion {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') : A'.occurringRDias ⊆ A.occurringRDias := by
  intro r hr
  rw [LEABox.mem_occurringRDias_iff] at hr
  obtain ⟨ψ, hψ, hrψ⟩ := hr
  have hU := mem_tableauUniverse_iff.1 (tableauExpansion_subset_tableauUniverse hexp hψ)
  rcases ψ with (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩) | (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩)
  · cases β with
    | diaRel _ r₀ _ =>
      simp only [LEAssertion.rDias_pos_diaRel, Finset.mem_singleton] at hrψ; subst hrψ
      exact LEABox.mem_occurringRDias_iff.2 hU.2.1
    | boxRel _ _ _ =>
      simp only [LEAssertion.rDias_pos_boxRel, Finset.notMem_empty] at hrψ
    | incRel _ _ =>
      simp only [LEAssertion.rDias_pos_incRel, Finset.notMem_empty] at hrψ
  · exact rDias_subset_of_mem_conceptUniverse hU.2 hrψ
  · exact rDias_subset_of_mem_conceptUniverse hU.2 hrψ
  · cases β with
    | diaRel _ r₀ _ =>
      simp only [LEAssertion.rDias_neg, LEAssertion.rDias_pos_diaRel,
        Finset.mem_singleton] at hrψ; subst hrψ
      exact LEABox.mem_occurringRDias_iff.2 hU.2.1
    | boxRel _ _ _ =>
      simp only [LEAssertion.rDias_neg, LEAssertion.rDias_pos_boxRel,
        Finset.notMem_empty] at hrψ
    | incRel _ _ =>
      simp only [LEAssertion.rDias_neg, LEAssertion.rDias_pos_incRel,
        Finset.notMem_empty] at hrψ
  · exact rDias_subset_of_mem_conceptUniverse hU.2 hrψ
  · exact rDias_subset_of_mem_conceptUniverse hU.2 hrψ

end DepthInvariantProofs

end

end Papers.arxiv_2307_09561
