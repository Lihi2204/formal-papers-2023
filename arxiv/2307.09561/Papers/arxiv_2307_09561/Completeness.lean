module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v3), https://arxiv.org/abs/2307.09561v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09561.TableauExamples
public import Papers.arxiv_2307_09561.Termination
public import Papers.arxiv_2307_09561.Soundness

/-!
# Completeness, Decidability, and the Finite Model Property

Proves the characteristic model-extension theorem adjoining classifying objects and features for
every formal concept in `M.frame.ComplexAlgebra` while conservatively preserving ABox satisfaction,
shows that every single-step and multi-step tableau expansion preserves satisfaction and
consistency, establishes the full equivalence between ABox consistency and acceptance by
`runTableauAlgorithm`, derives the unconditional finite model property, extends decidability to
acyclic TBoxes via unravelling, and packages joint non-vacuity and sharpness witnesses.

## Main declarations

- `ExtObj`, `ExtFeat`, `extI`, `extRBox`, `extRDia`, `extFrame`, `embedConcept`, `extModel`,
  `extModel_satisfiesAssertion_iff`, `extModel_satisfiesABox_iff`,
  `characteristic_model_extension`: characteristic extension of an $\mathrm{LE}$-$\mathcal{ALC}$
  model with classifying individuals, adjoint witnesses, and ABox-satisfaction preservation.
- `tableauRuleApplies_preserves_satisfaction`, `tableauExpansion_preserves_consistency`:
  single-step and multi-step completeness of the tableau rules.
- `isConsistentABox_iff_not_hasClash_saturateTableau`, `isConsistentABox_iff_runTableauAlgorithm`:
  soundness and completeness of `saturateTableau` and `runTableauAlgorithm`.
- `finiteModelProperty`: unconditional finite model property with explicit cardinality bounds.
- `isConsistentKB_iff_not_hasClash_saturateTableau`, `isConsistentKB_iff_runTableauAlgorithm`:
  extension of the tableau decision procedure to acyclic TBoxes (`LEIsAcyclicTBox T`).
- `nonDistrib_consistent_and_tableau_complete`: joint non-vacuity theorem on `example2ABox` and the
  non-distributive $M_3$ enriched formal context `NonClassical.EnrichedConceptFrame.diamondContext`.
- `canonicalModel_truth_false_without_occurringConcept`,
  `canonical_classInds_absent_of_not_occurringAtom`: sharpness witnesses showing that the
  occurring-concept hypotheses in `canonicalModel_truth` (Lemma 4) and
  `canonical_ofAttribute_atom_eq_ofObject` (Lemma 2) cannot be omitted.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 4.2 Finite Model Property Corollary
  (lines 1093–1098) and Section 4.3 (lines 1100–1162): Lemma 5 (Eq. (5)–Eq. (7), lines
  1104–1150), Theorem 3 (lines 1151–1158), and closing Remark 1 on acyclic TBoxes
  (lines 1160–1162).

## Formalization Notes

- Supplies `canonicalModel_truth_false_without_occurringConcept` for the omitted concept-occurrence
  hypothesis in Lemma 4 (`samplepaper.tex`, line 1043),
  `canonical_classInds_absent_of_not_occurringAtom` for the corresponding omission in Lemma 2
  (`samplepaper.tex`, lines 924–926), and establishes
  `finiteModelProperty` with explicit `(objUniverse A).card + 1` and `(featUniverse A).card + 1`
  bounds (see `Papers.arxiv_2307_09561.ModelBlowup` and `README.md#formalization-notes` for the
  refutation of the polynomial model-size claim in the Finite Model Property Corollary at line
  1093).
-/

namespace Papers.arxiv_2307_09561

open Order NonClassical

public section

universe u₁ u₂ u₃ u₄ u₅ w₁ w₂

section CharacteristicExtension

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

private lemma ofObject_le_iff_mem_extent {α β : Type*} {r : α → β → Prop} {a : α}
    {c : Concept α β r} :
    Concept.ofObject r a ≤ c ↔ a ∈ c.extent := by
  simp [Concept.ofObject]

private lemma le_ofAttribute_iff_mem_intent {α β : Type*} {r : α → β → Prop} {b : β}
    {c : Concept α β r} :
    c ≤ Concept.ofAttribute r b ↔ b ∈ c.intent := by
  simp [Concept.ofAttribute]

/-- Extended object domain `M.Obj ⊕ M.frame.ComplexAlgebra` adjoining a classifying object for
every formal concept in the complex algebra `M.frame.ComplexAlgebra`. -/
abbrev ExtObj (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    Type (max w₁ w₂) :=
  M.Obj ⊕ M.frame.ComplexAlgebra

/-- Extended feature domain `M.Feat ⊕ M.frame.ComplexAlgebra` adjoining a classifying feature for
every formal concept in the complex algebra `M.frame.ComplexAlgebra`. -/
abbrev ExtFeat (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    Type (max w₁ w₂) :=
  M.Feat ⊕ M.frame.ComplexAlgebra

/-- Canonical projection of extended objects into `M.frame.ComplexAlgebra`, sending `.inl a` to
`Concept.ofObject M.frame.I a` and `.inr c` to `c`. -/
@[expose] def evalExtObj
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    ExtObj M → M.frame.ComplexAlgebra
  | .inl a => Concept.ofObject M.frame.I a
  | .inr c => c

/-- Canonical projection of extended features into `M.frame.ComplexAlgebra`, sending `.inl x` to
`Concept.ofAttribute M.frame.I x` and `.inr c` to `c`. -/
@[expose] def evalExtFeat
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    ExtFeat M → M.frame.ComplexAlgebra
  | .inl x => Concept.ofAttribute M.frame.I x
  | .inr c => c

/-- Extended incidence relation on `ExtObj M × ExtFeat M` defined by lattice order in
`M.frame.ComplexAlgebra`. -/
@[expose] def extI
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (u : ExtObj M) (v : ExtFeat M) : Prop :=
  evalExtObj M u ≤ evalExtFeat M v

/-- Extended necessity accessibility relation on `ExtObj M × ExtFeat M`. -/
@[expose] def extRBox
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (u : ExtObj M) (v : ExtFeat M) : Prop :=
  evalExtObj M u ≤ M.frame.box r (evalExtFeat M v)

/-- Extended possibility accessibility relation on `ExtFeat M × ExtObj M`. -/
@[expose] def extRDia
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (v : ExtFeat M) (u : ExtObj M) : Prop :=
  M.frame.dia r (evalExtObj M u) ≤ evalExtFeat M v

@[simp] theorem extI_inl_inl
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (a : M.Obj) (x : M.Feat) :
    extI M (.inl a) (.inl x) ↔ M.frame.I a x :=
  Concept.ofObject_le_ofAttribute_iff

@[simp] theorem extRBox_inl_inl
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (a : M.Obj) (x : M.Feat) :
    extRBox M r (.inl a) (.inl x) ↔ M.frame.rBox r a x := by
  dsimp only [extRBox, evalExtObj, evalExtFeat]
  rw [ofObject_le_iff_mem_extent, EnrichedConceptFrame.box_extent]
  have hx : x ∈ (Concept.ofAttribute M.frame.I x).intent := by
    rw [← le_ofAttribute_iff_mem_intent]
  refine ⟨fun h ↦ @h x hx, fun h y hy ↦ ?_⟩
  have hsub : ({x} : Set M.Feat) ⊆ upperPolar (M.frame.rBox r) {a} := by simpa using h
  have hy' : y ∈ upperPolar M.frame.I (lowerPolar M.frame.I {x}) := hy
  have hmem := ((M.frame.compatBox r).2 a).upperPolar_lowerPolar_subset hsub hy'
  simpa using hmem

@[simp] theorem extRDia_inl_inl
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (x : M.Feat) (a : M.Obj) :
    extRDia M r (.inl x) (.inl a) ↔ M.frame.rDia r x a := by
  dsimp only [extRDia, evalExtObj, evalExtFeat]
  rw [le_ofAttribute_iff_mem_intent, EnrichedConceptFrame.dia_intent]
  have ha : a ∈ (Concept.ofObject M.frame.I a).extent := by
    rw [← ofObject_le_iff_mem_extent]
  refine ⟨fun h ↦ @h a ha, fun h b hb ↦ ?_⟩
  have hsub : ({a} : Set M.Obj) ⊆ upperPolar (M.frame.rDia r) {x} := by simpa using h
  have hb' : b ∈ lowerPolar M.frame.I (upperPolar M.frame.I {a}) := hb
  have hmem := ((M.frame.compatDia r).2 x).lowerPolar_upperPolar_subset hsub hb'
  simpa using hmem

theorem extI_isICompatibleBox
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) :
    Concept.IsICompatibleBox (extI M) (extRBox M r) := by
  refine ⟨fun v ↦ ?_, fun u ↦ ?_⟩
  · have heq : lowerPolar (extRBox M r) {v} =
        lowerPolar (extI M) {.inr (M.frame.box r (evalExtFeat M v))} := by
      ext u
      simp [extRBox, extI, evalExtFeat]
    rw [heq]
    exact (Concept.ofAttribute (extI M) (.inr (M.frame.box r (evalExtFeat M v)))).isExtent_extent
  · have heq : upperPolar (extRBox M r) {u} =
        upperPolar (extI M) {.inr (M.frame.diaBlack r (evalExtObj M u))} := by
      ext v
      simp only [upperPolar_singleton_eq, Set.mem_ofPred_eq, extRBox, extI, evalExtObj,
        EnrichedConceptFrame.box_def]
      exact (Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox r)
        (M.frame.compatBox r) _ _).symm
    rw [heq]
    exact (Concept.ofObject (extI M) (.inr (M.frame.diaBlack r (evalExtObj M u)))).isIntent_intent

theorem extI_isICompatibleDia
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) :
    Concept.IsICompatibleDia (extI M) (extRDia M r) := by
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have heq : lowerPolar (extRDia M r) {u} =
        upperPolar (extI M) {.inr (M.frame.dia r (evalExtObj M u))} := by
      ext v
      simp [extRDia, extI, evalExtObj]
    rw [heq]
    exact (Concept.ofObject (extI M) (.inr (M.frame.dia r (evalExtObj M u)))).isIntent_intent
  · have heq : upperPolar (extRDia M r) {v} =
        lowerPolar (extI M) {.inr (M.frame.boxBlack r (evalExtFeat M v))} := by
      ext u
      simp only [upperPolar_singleton_eq, lowerPolar_singleton_eq, Set.mem_ofPred_eq,
        extRDia, extI, evalExtFeat, EnrichedConceptFrame.dia_def]
      exact Concept.diaOp_le_iff_le_boxBlackOp M.frame.I (M.frame.rDia r)
        (M.frame.compatDia r) _ _
    rw [heq]
    exact
      (Concept.ofAttribute (extI M) (.inr (M.frame.boxBlack r (evalExtFeat M v)))).isExtent_extent

/-- Extended enriched concept frame `𝔽' = (ExtObj M, ExtFeat M, extI M, extRBox M, extRDia M)`. -/
@[reducible, expose] def extFrame
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    EnrichedConceptFrame (ExtObj M) (ExtFeat M) RBox RDia where
  I := extI M
  rBox := extRBox M
  rDia := extRDia M
  compatBox := extI_isICompatibleBox M
  compatDia := extI_isICompatibleDia M

/-- Canonical concept-lattice embedding `𝔓⁺(𝔽) ↪ 𝔓⁺(𝔽')` mapping `c` to `(I'^{(0)}[x_c],
I'^{(1)}[a_c])`. -/
@[expose] def embedConcept
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c : M.frame.ComplexAlgebra) : (extFrame M).ComplexAlgebra :=
  Concept.ofObject (extI M) (.inr c)

@[simp] theorem mem_embedConcept_extent
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c : M.frame.ComplexAlgebra) (u : ExtObj M) :
    u ∈ (embedConcept M c).extent ↔ evalExtObj M u ≤ c := by
  change u ∈ lowerPolar (extI M) (upperPolar (extI M) {Sum.inr c}) ↔ evalExtObj M u ≤ c
  simp only [mem_lowerPolar_iff, upperPolar_singleton_eq, Set.mem_ofPred_eq, extI, evalExtFeat]
  exact ⟨fun h ↦ @h (Sum.inr c) le_rfl, fun h v hv ↦ h.trans hv⟩

@[simp] theorem mem_embedConcept_intent
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c : M.frame.ComplexAlgebra) (v : ExtFeat M) :
    v ∈ (embedConcept M c).intent ↔ c ≤ evalExtFeat M v := by
  change v ∈ upperPolar (extI M) {Sum.inr c} ↔ c ≤ evalExtFeat M v
  simp [extI, evalExtObj]

theorem embedConcept_eq_ofAttribute
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c : M.frame.ComplexAlgebra) :
    embedConcept M c = Concept.ofAttribute (extI M) (.inr c) := by
  ext u
  rw [mem_embedConcept_extent]
  change evalExtObj M u ≤ c ↔ u ∈ lowerPolar (extI M) {Sum.inr c}
  simp [extI, evalExtFeat]

theorem embedConcept_inf
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c₁ c₂ : M.frame.ComplexAlgebra) :
    embedConcept M (c₁ ⊓ c₂) = embedConcept M c₁ ⊓ embedConcept M c₂ := by
  ext u
  simp only [Concept.extent_inf, Set.mem_inter_iff, mem_embedConcept_extent M, le_inf_iff]

theorem embedConcept_sup
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (c₁ c₂ : M.frame.ComplexAlgebra) :
    embedConcept M (c₁ ⊔ c₂) = embedConcept M c₁ ⊔ embedConcept M c₂ := by
  apply Concept.intent_injective
  ext v
  simp only [Concept.intent_sup, Set.mem_inter_iff, mem_embedConcept_intent M, sup_le_iff]

theorem embedConcept_box
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (c : M.frame.ComplexAlgebra) :
    embedConcept M (M.frame.box r c) = (extFrame M).box r (embedConcept M c) := by
  ext u
  simp only [mem_embedConcept_extent, EnrichedConceptFrame.box_def, Concept.boxOp_extent,
    mem_lowerPolar_iff, mem_embedConcept_intent, extFrame, extRBox]
  exact ⟨fun h v hv ↦ h.trans (M.frame.box_mono r hv), fun h ↦ @h (Sum.inr c) le_rfl⟩

theorem embedConcept_dia
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (c : M.frame.ComplexAlgebra) :
    embedConcept M (M.frame.dia r c) = (extFrame M).dia r (embedConcept M c) := by
  apply Concept.intent_injective
  ext v
  simp only [mem_embedConcept_intent, EnrichedConceptFrame.dia_def, Concept.diaOp_intent,
    mem_lowerPolar_iff, mem_embedConcept_extent, extFrame, extRDia]
  exact ⟨fun h u hu ↦ (M.frame.dia_mono r hu).trans h, fun h ↦ @h (Sum.inr c) le_rfl⟩

/-- Extended $\mathrm{LE}$-$\mathcal{ALC}$ model `M' = (𝔽', ·^{I'})` over `ExtObj M` and
`ExtFeat M`. -/
@[reducible, expose] def extModel
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    LEInterpretation OBJ FEAT RBox RDia ConceptName where
  Obj := ExtObj M
  Feat := ExtFeat M
  frame := extFrame M
  objVal a := .inl (M.objVal a)
  featVal x := .inl (M.featVal x)
  conceptVal D := embedConcept M (M.conceptVal D)

theorem eval_extModel
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    C.eval (extModel M) = embedConcept M (C.eval M) := by
  induction C with
  | atom _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, embedConcept_inf M]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, embedConcept_sup M]
  | dia r _ ih => simp [ih, embedConcept_dia M]
  | box r _ ih => simp [ih, embedConcept_box M]

/-- The characteristic extension `extModel M` satisfies an assertion `φ` if and only if `M`
satisfies `φ`. -/
theorem extModel_satisfiesAssertion_iff
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (φ : LEAssertion OBJ FEAT RBox RDia ConceptName) :
    (extModel M).SatisfiesAssertion φ ↔ M.SatisfiesAssertion φ := by
  have hext (C : LEConcept RBox RDia ConceptName) (a : M.Obj) :
      (.inl a : (extModel M).Obj) ∈ (C.eval (extModel M)).extent ↔ a ∈ (C.eval M).extent := by
    rw [eval_extModel, mem_embedConcept_extent]
    exact ofObject_le_iff_mem_extent
  have hint (C : LEConcept RBox RDia ConceptName) (x : M.Feat) :
      (.inl x : (extModel M).Feat) ∈ (C.eval (extModel M)).intent ↔ x ∈ (C.eval M).intent := by
    rw [eval_extModel, mem_embedConcept_intent]
    exact le_ofAttribute_iff_mem_intent
  rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · exact extRBox_inl_inl M r (M.objVal a) (M.featVal x)
    · exact extRDia_inl_inl M r (M.featVal x) (M.objVal a)
    · exact extI_inl_inl M (M.objVal a) (M.featVal x)
  · exact hext C (M.objVal a)
  · exact hint C (M.featVal x)
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · exact not_congr (extRBox_inl_inl M r (M.objVal a) (M.featVal x))
    · exact not_congr (extRDia_inl_inl M r (M.featVal x) (M.objVal a))
    · exact not_congr (extI_inl_inl M (M.objVal a) (M.featVal x))
  · exact not_congr (hext C (M.objVal a))
  · exact not_congr (hint C (M.featVal x))

/-- The characteristic extension `extModel M` satisfies an ABox `A` if and only if `M` satisfies
`A`. -/
theorem extModel_satisfiesABox_iff
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    (extModel M).SatisfiesABox A ↔ M.SatisfiesABox A :=
  forall₂_congr fun φ _ ↦ extModel_satisfiesAssertion_iff M φ

/-- Characteristic model-extension theorem: every $\mathrm{LE}$-$\mathcal{ALC}$ interpretation `M`
extends conservatively to `extModel M`, which preserves satisfaction of every ABox `A`, supplies
classifying individuals `a_C, x_C` for every concept `C`, adjoint object witnesses `♦_r u, ◇_r u`,
and adjoint feature witnesses `■_r v, □_r v`, and preserves concept extents and intents on `M.Obj`
and `M.Feat`. -/
theorem characteristic_model_extension
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    (∀ A : LEABox OBJ FEAT RBox RDia ConceptName,
      M.SatisfiesABox A ↔ (extModel M).SatisfiesABox A) ∧
    (∀ C : LEConcept RBox RDia ConceptName,
      let aC : (extModel M).Obj := .inr (C.eval M)
      let xC : (extModel M).Feat := .inr (C.eval M)
      C.eval (extModel M) = Concept.ofObject (extModel M).frame.I aC ∧
      C.eval (extModel M) = Concept.ofAttribute (extModel M).frame.I xC ∧
      aC ∈ (C.eval (extModel M)).extent ∧
      xC ∈ (C.eval (extModel M)).intent) ∧
    (∀ (u : (extModel M).Obj) (r : RBox), ∃ u' : (extModel M).Obj,
      upperPolar (extModel M).frame.I {u'} = upperPolar ((extModel M).frame.rBox r) {u}) ∧
    (∀ (u : (extModel M).Obj) (r : RDia), ∃ u' : (extModel M).Obj,
      upperPolar (extModel M).frame.I {u'} = lowerPolar ((extModel M).frame.rDia r) {u}) ∧
    (∀ (v : (extModel M).Feat) (r : RDia), ∃ v' : (extModel M).Feat,
      lowerPolar (extModel M).frame.I {v'} = upperPolar ((extModel M).frame.rDia r) {v}) ∧
    (∀ (v : (extModel M).Feat) (r : RBox), ∃ v' : (extModel M).Feat,
      lowerPolar (extModel M).frame.I {v'} = lowerPolar ((extModel M).frame.rBox r) {v}) ∧
    (∀ C : LEConcept RBox RDia ConceptName,
      (∀ a : M.Obj,
        a ∈ (C.eval M).extent ↔ (.inl a : (extModel M).Obj) ∈ (C.eval (extModel M)).extent) ∧
      (∀ x : M.Feat,
        x ∈ (C.eval M).intent ↔ (.inl x : (extModel M).Feat) ∈ (C.eval (extModel M)).intent)) := by
  refine ⟨fun A ↦ (extModel_satisfiesABox_iff M A).symm, fun C ↦ ?_, fun u r ↦ ?_, fun u r ↦ ?_,
    fun v r ↦ ?_, fun v r ↦ ?_, fun C ↦ ?_⟩
  · dsimp only
    rw [eval_extModel]
    exact ⟨rfl, embedConcept_eq_ofAttribute M (C.eval M),
      (mem_embedConcept_extent M (C.eval M) (.inr (C.eval M))).2 le_rfl,
      (mem_embedConcept_intent M (C.eval M) (.inr (C.eval M))).2 le_rfl⟩
  · refine ⟨.inr (M.frame.diaBlack r (evalExtObj M u)), ?_⟩
    ext v
    simp only [extModel, extFrame, upperPolar_singleton_eq, Set.mem_ofPred_eq, extI, extRBox,
      evalExtObj, EnrichedConceptFrame.box_def]
    exact Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox r)
      (M.frame.compatBox r) _ _
  · refine ⟨.inr (M.frame.dia r (evalExtObj M u)), ?_⟩
    ext v
    simp [extModel, extFrame, extI, extRDia, evalExtObj]
  · refine ⟨.inr (M.frame.boxBlack r (evalExtFeat M v)), ?_⟩
    ext u
    simp only [extModel, extFrame, lowerPolar_singleton_eq, upperPolar_singleton_eq,
      Set.mem_ofPred_eq, extI, extRDia, evalExtFeat, EnrichedConceptFrame.dia_def]
    exact (Concept.diaOp_le_iff_le_boxBlackOp M.frame.I (M.frame.rDia r)
      (M.frame.compatDia r) _ _).symm
  · refine ⟨.inr (M.frame.box r (evalExtFeat M v)), ?_⟩
    ext u
    simp [extModel, extFrame, extI, extRBox, evalExtFeat]
  · refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · rw [eval_extModel, mem_embedConcept_extent]
      exact ofObject_le_iff_mem_extent.symm
    · rw [eval_extModel, mem_embedConcept_intent]
      exact le_ofAttribute_iff_mem_intent.symm

end CharacteristicExtension

section TableauModelEvaluation

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

/-- Interpretation of tableau object constants `TableauObj` inside `ExtObj M`. -/
@[expose] def interpTableauObj
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    TableauObj OBJ RBox RDia ConceptName → ExtObj M
  | .inl C => .inr (C.eval M)
  | .inr (.orig a) => .inl (M.objVal a)
  | .inr (.diaBlackClass r C) => .inr (M.frame.diaBlack r (C.eval M))
  | .inr (.diaBlack r b) =>
    .inr (M.frame.diaBlack r (evalExtObj M (interpTableauObj M (.inr b))))
  | .inr (.dia r b) =>
    .inr (M.frame.dia r (evalExtObj M (interpTableauObj M (.inr b))))

/-- Interpretation of tableau feature constants `TableauFeat` inside `ExtFeat M`. -/
@[expose] def interpTableauFeat
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    TableauFeat FEAT RBox RDia ConceptName → ExtFeat M
  | .inl C => .inr (C.eval M)
  | .inr (.orig x) => .inl (M.featVal x)
  | .inr (.boxBlackClass r C) => .inr (M.frame.boxBlack r (C.eval M))
  | .inr (.boxBlack r y) =>
    .inr (M.frame.boxBlack r (evalExtFeat M (interpTableauFeat M (.inr y))))
  | .inr (.box r y) =>
    .inr (M.frame.box r (evalExtFeat M (interpTableauFeat M (.inr y))))

@[simp] theorem evalExtObj_interpTableauObj_orig
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) (a : OBJ) :
    evalExtObj M (interpTableauObj M (.orig a)) = Concept.ofObject M.frame.I (M.objVal a) := by
  change evalExtObj M (interpTableauObj M (.inr (.orig a))) = _
  simp only [interpTableauObj, evalExtObj]

@[simp] theorem evalExtObj_interpTableauObj_classObj
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    evalExtObj M (interpTableauObj M (.classObj C)) = C.eval M := by
  change evalExtObj M (interpTableauObj M (.inl C)) = _
  simp only [interpTableauObj, evalExtObj]

@[simp] theorem evalExtObj_interpTableauObj_diaBlack
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (b : TableauObj OBJ RBox RDia ConceptName) :
    evalExtObj M (interpTableauObj M (b.diaBlack r)) =
      M.frame.diaBlack r (evalExtObj M (interpTableauObj M b)) := by
  rcases b with C | b
  · change evalExtObj M (interpTableauObj M (.inr (.diaBlackClass r C))) = _
    simp only [interpTableauObj, evalExtObj]
  · change evalExtObj M (interpTableauObj M (.inr (.diaBlack r b))) = _
    cases b <;> simp only [interpTableauObj, evalExtObj]

@[simp] theorem evalExtObj_interpTableauObj_dia
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (b : TableauObj OBJ RBox RDia ConceptName) :
    evalExtObj M (interpTableauObj M (b.dia r)) =
      M.frame.dia r (evalExtObj M (interpTableauObj M b)) := by
  rcases b with C | b
  · change evalExtObj M (interpTableauObj M (.inl (.dia r C))) = _
    simp only [interpTableauObj, evalExtObj, LEConcept.eval_dia]
  · change evalExtObj M (interpTableauObj M (.inr (.dia r b))) = _
    cases b <;> simp only [interpTableauObj, evalExtObj]

@[simp] theorem evalExtFeat_interpTableauFeat_orig
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) (x : FEAT) :
    evalExtFeat M (interpTableauFeat M (.orig x)) =
      Concept.ofAttribute M.frame.I (M.featVal x) := by
  change evalExtFeat M (interpTableauFeat M (.inr (.orig x))) = _
  simp only [interpTableauFeat, evalExtFeat]

@[simp] theorem evalExtFeat_interpTableauFeat_classFeat
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    evalExtFeat M (interpTableauFeat M (.classFeat C)) = C.eval M := by
  change evalExtFeat M (interpTableauFeat M (.inl C)) = _
  simp only [interpTableauFeat, evalExtFeat]

@[simp] theorem evalExtFeat_interpTableauFeat_boxBlack
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (y : TableauFeat FEAT RBox RDia ConceptName) :
    evalExtFeat M (interpTableauFeat M (y.boxBlack r)) =
      M.frame.boxBlack r (evalExtFeat M (interpTableauFeat M y)) := by
  rcases y with C | y
  · change evalExtFeat M (interpTableauFeat M (.inr (.boxBlackClass r C))) = _
    simp only [interpTableauFeat, evalExtFeat]
  · change evalExtFeat M (interpTableauFeat M (.inr (.boxBlack r y))) = _
    cases y <;> simp only [interpTableauFeat, evalExtFeat]

@[simp] theorem evalExtFeat_interpTableauFeat_box
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (y : TableauFeat FEAT RBox RDia ConceptName) :
    evalExtFeat M (interpTableauFeat M (y.box r)) =
      M.frame.box r (evalExtFeat M (interpTableauFeat M y)) := by
  rcases y with C | y
  · change evalExtFeat M (interpTableauFeat M (.inl (.box r C))) = _
    simp only [interpTableauFeat, evalExtFeat, LEConcept.eval_box]
  · change evalExtFeat M (interpTableauFeat M (.inr (.box r y))) = _
    cases y <;> simp only [interpTableauFeat, evalExtFeat]

/-- Interpretation over `extFrame M` evaluating tableau individuals `TableauObj` and `TableauFeat`.
-/
@[reducible, expose] def tableauModelOf
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    LEInterpretation (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName where
  Obj := ExtObj M
  Feat := ExtFeat M
  frame := extFrame M
  objVal := interpTableauObj M
  featVal := interpTableauFeat M
  conceptVal D := embedConcept M (M.conceptVal D)

theorem eval_tableauModelOf
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    C.eval (tableauModelOf M) = embedConcept M (C.eval M) := by
  induction C with
  | atom _ => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, embedConcept_inf M]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, embedConcept_sup M]
  | dia r _ ih => simp [ih, embedConcept_dia M]
  | box r _ ih => simp [ih, embedConcept_box M]

/-- Characterization of positive incidence satisfaction in `tableauModelOf M`. -/
theorem tableauModelOf_satisfies_incRel
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (b : TableauObj OBJ RBox RDia ConceptName) (y : TableauFeat FEAT RBox RDia ConceptName) :
    (tableauModelOf M).SatisfiesPosAssertion (.rel (.incRel b y)) ↔
      evalExtObj M (interpTableauObj M b) ≤ evalExtFeat M (interpTableauFeat M y) := by
  cases M; rfl

/-- Characterization of positive box-role satisfaction in `tableauModelOf M`. -/
theorem tableauModelOf_satisfies_boxRel
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (b : TableauObj OBJ RBox RDia ConceptName) (r : RBox)
    (y : TableauFeat FEAT RBox RDia ConceptName) :
    (tableauModelOf M).SatisfiesPosAssertion (.rel (.boxRel b r y)) ↔
      evalExtObj M (interpTableauObj M b) ≤
        M.frame.box r (evalExtFeat M (interpTableauFeat M y)) := by
  cases M; rfl

/-- Characterization of positive diamond-role satisfaction in `tableauModelOf M`. -/
theorem tableauModelOf_satisfies_diaRel
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (y : TableauFeat FEAT RBox RDia ConceptName) (r : RDia)
    (b : TableauObj OBJ RBox RDia ConceptName) :
    (tableauModelOf M).SatisfiesPosAssertion (.rel (.diaRel y r b)) ↔
      M.frame.dia r (evalExtObj M (interpTableauObj M b)) ≤
        evalExtFeat M (interpTableauFeat M y) := by
  cases M; rfl

/-- Characterization of positive object-concept satisfaction in `tableauModelOf M`. -/
theorem tableauModelOf_satisfies_objMem
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (b : TableauObj OBJ RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
    (tableauModelOf M).SatisfiesPosAssertion (.objMem b C) ↔
      evalExtObj M (interpTableauObj M b) ≤ C.eval M := by
  simp [LEInterpretation.satisfiesPosAssertion_objMem, eval_tableauModelOf M, tableauModelOf]

/-- Characterization of positive feature-concept satisfaction in `tableauModelOf M`. -/
theorem tableauModelOf_satisfies_featMem
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (y : TableauFeat FEAT RBox RDia ConceptName) (C : LEConcept RBox RDia ConceptName) :
    (tableauModelOf M).SatisfiesPosAssertion (.featMem y C) ↔
      C.eval M ≤ evalExtFeat M (interpTableauFeat M y) := by
  simp [LEInterpretation.satisfiesPosAssertion_featMem, eval_tableauModelOf M, tableauModelOf]

end TableauModelEvaluation

section RuleSoundnessAndCompleteness

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

theorem tableauModelOf_satisfiesABox_embedABox
    {M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName}
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    (hM : M.SatisfiesABox A) :
    (tableauModelOf M).SatisfiesABox (embedABox A) := by
  intro ψ hψ
  rcases mem_embedABox_iff.1 hψ with ⟨φ, hφ, rfl⟩
  have hφM := hM φ hφ
  rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_boxRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact (extRBox_inl_inl M r (M.objVal a) (M.featVal x)).2 hφM
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_diaRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact (extRDia_inl_inl M r (M.featVal x) (M.objVal a)).2 hφM
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_incRel,
        LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_incRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact (extI_inl_inl M (M.objVal a) (M.featVal x)).2 hφM
  · simp only [embedAssertion_pos, embedPosAssertion_objMem,
      LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_objMem,
      evalExtObj_interpTableauObj_orig]
    exact ofObject_le_iff_mem_extent.2 hφM
  · simp only [embedAssertion_pos, embedPosAssertion_featMem,
      LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_featMem,
      evalExtFeat_interpTableauFeat_orig]
    exact le_ofAttribute_iff_mem_intent.2 hφM
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEInterpretation.satisfiesAssertion_neg, tableauModelOf_satisfies_boxRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact fun h ↦ hφM ((extRBox_inl_inl M r (M.objVal a) (M.featVal x)).1 h)
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEInterpretation.satisfiesAssertion_neg, tableauModelOf_satisfies_diaRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact fun h ↦ hφM ((extRDia_inl_inl M r (M.featVal x) (M.objVal a)).1 h)
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_incRel,
        LEInterpretation.satisfiesAssertion_neg, tableauModelOf_satisfies_incRel,
        evalExtObj_interpTableauObj_orig, evalExtFeat_interpTableauFeat_orig]
      exact fun h ↦ hφM ((extI_inl_inl M (M.objVal a) (M.featVal x)).1 h)
  · simp only [embedAssertion_neg, embedPosAssertion_objMem,
      LEInterpretation.satisfiesAssertion_neg, tableauModelOf_satisfies_objMem,
      evalExtObj_interpTableauObj_orig]
    exact fun h ↦ hφM (ofObject_le_iff_mem_extent.1 h)
  · simp only [embedAssertion_neg, embedPosAssertion_featMem,
      LEInterpretation.satisfiesAssertion_neg, tableauModelOf_satisfies_featMem,
      evalExtFeat_interpTableauFeat_orig]
    exact fun h ↦ hφM (le_ofAttribute_iff_mem_intent.1 h)

theorem tableauRuleApplies_preserves_satisfaction
    {M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName}
    {A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hA' : (tableauModelOf M).SatisfiesABox A') (hrule : TableauRuleApplies A' added) :
    (tableauModelOf M).SatisfiesABox (A' ∪ added) := by
  intro ψ hψ
  rcases Finset.mem_union.1 hψ with hψ | hψ
  · exact hA' ψ hψ
  cases hrule with
  | create C _ =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_objMem,
        evalExtObj_interpTableauObj_classObj, le_refl]
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_featMem,
        evalExtFeat_interpTableauFeat_classFeat, le_refl]
  | basicI b y C hb hy =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have hb' := (tableauModelOf_satisfies_objMem M b C).1 (hA' _ hb)
    have hy' := (tableauModelOf_satisfies_featMem M y C).1 (hA' _ hy)
    exact (tableauModelOf_satisfies_incRel M b y).2 (hb'.trans hy')
  | andObj b C₁ C₂ hb =>
    have h := (tableauModelOf_satisfies_objMem M b (C₁.and C₂)).1 (hA' _ hb)
    rw [LEConcept.eval_and, le_inf_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · exact (tableauModelOf_satisfies_objMem M b C₁).2 h.1
    · exact (tableauModelOf_satisfies_objMem M b C₂).2 h.2
  | orFeat y C₁ C₂ hy =>
    have h := (tableauModelOf_satisfies_featMem M y (C₁.or C₂)).1 (hA' _ hy)
    rw [LEConcept.eval_or, sup_le_iff] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · exact (tableauModelOf_satisfies_featMem M y C₁).2 h.1
    · exact (tableauModelOf_satisfies_featMem M y C₂).2 h.2
  | compatBoxFeat b r y h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h' := (tableauModelOf_satisfies_incRel M b (y.box r)).1 (hA' _ h)
    rw [evalExtFeat_interpTableauFeat_box] at h'
    exact (tableauModelOf_satisfies_boxRel M b r y).2 h'
  | compatDiaFeat b r y h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h' := (tableauModelOf_satisfies_incRel M b (y.boxBlack r)).1 (hA' _ h)
    rw [evalExtFeat_interpTableauFeat_boxBlack] at h'
    exact (tableauModelOf_satisfies_diaRel M y r b).2
      ((Concept.diaOp_le_iff_le_boxBlackOp M.frame.I (M.frame.rDia r)
        (M.frame.compatDia r) _ _).2 h')
  | boxRule b r C y hb hy =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have hb' := (tableauModelOf_satisfies_objMem M b (.box r C)).1 (hA' _ hb)
    have hy' := (tableauModelOf_satisfies_featMem M y C).1 (hA' _ hy)
    rw [LEConcept.eval_box] at hb'
    exact (tableauModelOf_satisfies_boxRel M b r y).2 (hb'.trans (M.frame.box_mono r hy'))
  | diaRule y r C b hy hb =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have hy' := (tableauModelOf_satisfies_featMem M y (.dia r C)).1 (hA' _ hy)
    have hb' := (tableauModelOf_satisfies_objMem M b C).1 (hA' _ hb)
    rw [LEConcept.eval_dia] at hy'
    exact (tableauModelOf_satisfies_diaRel M y r b).2 ((M.frame.dia_mono r hb').trans hy')
  | compatDiaObj r b y h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h' := (tableauModelOf_satisfies_incRel M (b.dia r) y).1 (hA' _ h)
    rw [evalExtObj_interpTableauObj_dia] at h'
    exact (tableauModelOf_satisfies_diaRel M y r b).2 h'
  | compatBoxObj r b y h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h' := (tableauModelOf_satisfies_incRel M (b.diaBlack r) y).1 (hA' _ h)
    rw [evalExtObj_interpTableauObj_diaBlack] at h'
    exact (tableauModelOf_satisfies_boxRel M b r y).2
      ((Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox r)
        (M.frame.compatBox r) _ _).1 h')
  | andObjInv b C₁ C₂ h1 h2 _ =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h1' := (tableauModelOf_satisfies_objMem M b C₁).1 (hA' _ h1)
    have h2' := (tableauModelOf_satisfies_objMem M b C₂).1 (hA' _ h2)
    exact (tableauModelOf_satisfies_objMem M b (C₁.and C₂)).2 (le_inf h1' h2')
  | orFeatInv y C₁ C₂ h1 h2 _ =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    have h1' := (tableauModelOf_satisfies_featMem M y C₁).1 (hA' _ h1)
    have h2' := (tableauModelOf_satisfies_featMem M y C₂).1 (hA' _ h2)
    exact (tableauModelOf_satisfies_featMem M y (C₁.or C₂)).2 (sup_le h1' h2')
  | adjBox b r y h =>
    have h' := (tableauModelOf_satisfies_boxRel M b r y).1 (hA' _ h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_incRel,
        evalExtObj_interpTableauObj_diaBlack]
      exact (Concept.diaBlackOp_le_iff_le_boxOp M.frame.I (M.frame.rBox r)
        (M.frame.compatBox r) _ _).2 h'
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_incRel,
        evalExtFeat_interpTableauFeat_box]
      exact h'
  | adjDia y r b h =>
    have h' := (tableauModelOf_satisfies_diaRel M y r b).1 (hA' _ h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_incRel,
        evalExtObj_interpTableauObj_dia]
      exact h'
    · simp only [LEInterpretation.satisfiesAssertion_pos, tableauModelOf_satisfies_incRel,
        evalExtFeat_interpTableauFeat_boxBlack]
      exact (Concept.diaOp_le_iff_le_boxBlackOp M.frame.I (M.frame.rDia r)
        (M.frame.compatDia r) _ _).1 h'
  | negObj b C h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    intro hinc
    exact (hA' _ h) ((tableauModelOf_satisfies_objMem M b C).2
      (by simpa using (tableauModelOf_satisfies_incRel M b (.classFeat C)).1 hinc))
  | negFeat y C h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    intro hinc
    exact (hA' _ h) ((tableauModelOf_satisfies_featMem M y C).2
      (by simpa using (tableauModelOf_satisfies_incRel M (.classObj C) y).1 hinc))
  | appendFeat b C h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    exact (tableauModelOf_satisfies_objMem M b C).2
      (by simpa using (tableauModelOf_satisfies_incRel M b (.classFeat C)).1 (hA' _ h))
  | appendObj C y h =>
    simp only [Finset.mem_singleton] at hψ; subst hψ
    exact (tableauModelOf_satisfies_featMem M y C).2
      (by simpa using (tableauModelOf_satisfies_incRel M (.classObj C) y).1 (hA' _ h))

theorem tableauExpansion_preserves_satisfaction
    {M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName}
    {A₀ A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hA₀ : (tableauModelOf M).SatisfiesABox A₀) (hexp : TableauExpansion A₀ A') :
    (tableauModelOf M).SatisfiesABox A' := by
  induction hexp with
  | refl => exact hA₀
  | tail _ hstep ih =>
    obtain ⟨added, hrule, rfl⟩ := hstep
    exact tableauRuleApplies_preserves_satisfaction ih hrule

/-- Multi-step completeness of tableau expansion: if `A` is consistent and `A'` is obtained by any
multi-step tableau expansion from `embedABox A`, then `A'` is satisfiable in `tableauModelOf M` and
therefore clash-free (`¬ HasClash A'`). -/
theorem tableauExpansion_preserves_consistency
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hcons : IsConsistentABox A) (hexp : TableauExpansion (embedABox A) A') :
    (∃ M : LEInterpretation.{max u₁ u₃ u₄ u₅, max u₂ u₃ u₄ u₅, u₃, u₄, u₅,
        max u₁ u₂ u₃ u₄ u₅, max u₁ u₂ u₃ u₄ u₅}
      (TableauObj OBJ RBox RDia ConceptName) (TableauFeat FEAT RBox RDia ConceptName)
      RBox RDia ConceptName, M.SatisfiesABox A') ∧ ¬ HasClash A' := by
  obtain ⟨M, hM⟩ := hcons
  have hA' : (tableauModelOf M).SatisfiesABox A' :=
    tableauExpansion_preserves_satisfaction (tableauModelOf_satisfiesABox_embedABox hM) hexp
  refine ⟨⟨tableauModelOf M, hA'⟩, ?_⟩
  rintro ⟨β, hpos, hneg⟩
  exact hA' _ hneg (hA' _ hpos)

end RuleSoundnessAndCompleteness

section ULiftInterp

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}

@[reducible] private def uliftInterp.{v₁, v₂}
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName) :
    LEInterpretation.{u₁, u₂, u₃, u₄, u₅, max w₁ v₁, max w₂ v₂}
      OBJ FEAT RBox RDia ConceptName where
  Obj := ULift.{v₁} M.Obj
  Feat := ULift.{v₂} M.Feat
  frame :=
    { I := fun a x ↦ M.frame.I a.down x.down
      rBox := fun r a x ↦ M.frame.rBox r a.down x.down
      rDia := fun r x a ↦ M.frame.rDia r x.down a.down
      compatBox := fun r ↦
        ⟨fun x ↦ by
          obtain ⟨c, hc⟩ := Concept.isExtent_iff_exists_concept.1 ((M.frame.compatBox r).1 x.down)
          refine Concept.isExtent_iff_exists_concept.2
            ⟨{ extent := ULift.up '' c.extent
               intent := ULift.up '' c.intent
               upperPolar_extent := by
                 ext ⟨y⟩
                 simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.upperPolar_extent y
               lowerPolar_intent := by
                 ext ⟨b⟩
                 simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.lowerPolar_intent b }, ?_⟩
          ext ⟨b⟩
          simp only [Set.mem_image, ULift.up_inj, exists_eq_right, hc, lowerPolar_singleton_eq,
            Set.mem_ofPred_eq],
         fun a ↦ by
          obtain ⟨c, hc⟩ := Concept.isIntent_iff_exists_concept.1 ((M.frame.compatBox r).2 a.down)
          refine Concept.isIntent_iff_exists_concept.2
            ⟨{ extent := ULift.up '' c.extent
               intent := ULift.up '' c.intent
               upperPolar_extent := by
                 ext ⟨y⟩
                 simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.upperPolar_extent y
               lowerPolar_intent := by
                 ext ⟨b⟩
                 simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.lowerPolar_intent b }, ?_⟩
          ext ⟨y⟩
          simp only [Set.mem_image, ULift.up_inj, exists_eq_right, hc, upperPolar_singleton_eq,
            Set.mem_ofPred_eq]⟩
      compatDia := fun r ↦
        ⟨fun a ↦ by
          obtain ⟨c, hc⟩ := Concept.isIntent_iff_exists_concept.1 ((M.frame.compatDia r).1 a.down)
          refine Concept.isIntent_iff_exists_concept.2
            ⟨{ extent := ULift.up '' c.extent
               intent := ULift.up '' c.intent
               upperPolar_extent := by
                 ext ⟨y⟩
                 simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.upperPolar_extent y
               lowerPolar_intent := by
                 ext ⟨b⟩
                 simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.lowerPolar_intent b }, ?_⟩
          ext ⟨y⟩
          simp only [Set.mem_image, ULift.up_inj, exists_eq_right, hc, lowerPolar_singleton_eq,
            Set.mem_ofPred_eq],
         fun x ↦ by
          obtain ⟨c, hc⟩ := Concept.isExtent_iff_exists_concept.1 ((M.frame.compatDia r).2 x.down)
          refine Concept.isExtent_iff_exists_concept.2
            ⟨{ extent := ULift.up '' c.extent
               intent := ULift.up '' c.intent
               upperPolar_extent := by
                 ext ⟨y⟩
                 simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.upperPolar_extent y
               lowerPolar_intent := by
                 ext ⟨b⟩
                 simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
                   forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
                 exact Set.ext_iff.1 c.lowerPolar_intent b }, ?_⟩
          ext ⟨b⟩
          simp only [Set.mem_image, ULift.up_inj, exists_eq_right, hc, upperPolar_singleton_eq,
            Set.mem_ofPred_eq]⟩ }
  objVal a := ULift.up (M.objVal a)
  featVal x := ULift.up (M.featVal x)
  conceptVal D :=
    { extent := ULift.up '' (M.conceptVal D).extent
      intent := ULift.up '' (M.conceptVal D).intent
      upperPolar_extent := by
        ext ⟨y⟩
        simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
        exact Set.ext_iff.1 (M.conceptVal D).upperPolar_extent y
      lowerPolar_intent := by
        ext ⟨b⟩
        simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right]
        exact Set.ext_iff.1 (M.conceptVal D).lowerPolar_intent b }

private lemma eval_uliftInterp.{v₁, v₂}
    (M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).extent =
      ULift.up '' (C.eval M).extent ∧
    (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).intent =
      ULift.up '' (C.eval M).intent := by
  let M' := uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M
  have hup_inter_obj (s t : Set M.Obj) :
      (ULift.up.{v₁} '' s) ∩ (ULift.up.{v₁} '' t) = ULift.up.{v₁} '' (s ∩ t) :=
    (Set.image_inter ULift.up_injective).symm
  have hup_inter_feat (s t : Set M.Feat) :
      (ULift.up.{v₂} '' s) ∩ (ULift.up.{v₂} '' t) = ULift.up.{v₂} '' (s ∩ t) :=
    (Set.image_inter ULift.up_injective).symm
  change (C.eval M').extent = ULift.up '' (C.eval M).extent ∧
    (C.eval M').intent = ULift.up '' (C.eval M).intent
  induction C with
  | atom D => exact ⟨rfl, rfl⟩
  | and C₁ C₂ ih₁ ih₂ =>
    have hext : (C₁.and C₂ |>.eval M').extent = ULift.up '' (C₁.and C₂ |>.eval M).extent := by
      rw [LEConcept.eval_and, Concept.extent_inf, ih₁.1, ih₂.1, hup_inter_obj]
      rfl
    refine ⟨hext, ?_⟩
    rw [← (C₁.and C₂ |>.eval M').upperPolar_extent, hext]
    ext ⟨x⟩
    simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right, M', uliftInterp]
    exact Set.ext_iff.1 (C₁.and C₂ |>.eval M).upperPolar_extent x
  | or C₁ C₂ ih₁ ih₂ =>
    have hint : (C₁.or C₂ |>.eval M').intent = ULift.up '' (C₁.or C₂ |>.eval M).intent := by
      rw [LEConcept.eval_or, Concept.intent_sup, ih₁.2, ih₂.2, hup_inter_feat]
      rfl
    refine ⟨?_, hint⟩
    rw [← (C₁.or C₂ |>.eval M').lowerPolar_intent, hint]
    ext ⟨a⟩
    simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right, M', uliftInterp]
    exact Set.ext_iff.1 (C₁.or C₂ |>.eval M).lowerPolar_intent a
  | box r C₁ ih₁ =>
    have hext : (C₁.box r |>.eval M').extent = ULift.up '' (C₁.box r |>.eval M).extent := by
      ext ⟨a⟩
      simp only [LEConcept.eval_box, EnrichedConceptFrame.box_extent, mem_lowerPolar_iff,
        ih₁.2, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        ULift.up_inj, exists_eq_right, M', uliftInterp]
    refine ⟨hext, ?_⟩
    rw [← (C₁.box r |>.eval M').upperPolar_extent, hext]
    ext ⟨x⟩
    simp only [mem_upperPolar_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right, M', uliftInterp]
    exact Set.ext_iff.1 (C₁.box r |>.eval M).upperPolar_extent x
  | dia r C₁ ih₁ =>
    have hint : (C₁.dia r |>.eval M').intent = ULift.up '' (C₁.dia r |>.eval M).intent := by
      ext ⟨x⟩
      simp only [LEConcept.eval_dia, EnrichedConceptFrame.dia_intent, mem_lowerPolar_iff,
        ih₁.1, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        ULift.up_inj, exists_eq_right, M', uliftInterp]
    refine ⟨?_, hint⟩
    rw [← (C₁.dia r |>.eval M').lowerPolar_intent, hint]
    ext ⟨a⟩
    simp only [mem_lowerPolar_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, ULift.up_inj, exists_eq_right, M', uliftInterp]
    exact Set.ext_iff.1 (C₁.dia r |>.eval M).lowerPolar_intent a

private lemma uliftInterp_satisfiesABox.{v₁, v₂}
    {M : LEInterpretation.{u₁, u₂, u₃, u₄, u₅, w₁, w₂} OBJ FEAT RBox RDia ConceptName}
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    (hM : M.SatisfiesABox A) :
    (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M).SatisfiesABox A := by
  intro φ hφ
  have hφM := hM φ hφ
  rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩ <;> exact hφM
  · change ULift.up (M.objVal a) ∈
      (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).extent
    rw [(eval_uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M C).1]
    exact Set.mem_image_of_mem ULift.up hφM
  · change ULift.up (M.featVal x) ∈
      (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).intent
    rw [(eval_uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M C).2]
    exact Set.mem_image_of_mem ULift.up hφM
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩ <;> exact hφM
  · change ULift.up (M.objVal a) ∉
      (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).extent
    rw [(eval_uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M C).1,
      Set.mem_image_iff_of_inverse ULift.down_up ULift.up_down]
    exact hφM
  · change ULift.up (M.featVal x) ∉
      (C.eval (uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M)).intent
    rw [(eval_uliftInterp.{u₁, u₂, u₃, u₄, u₅, w₁, w₂, v₁, v₂} M C).2,
      Set.mem_image_iff_of_inverse ULift.down_up ULift.up_down]
    exact hφM

end ULiftInterp

section Decidability

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

/-- Soundness and completeness of the saturated tableau expansion: an ABox `A` is consistent if and
only if its canonical saturated expansion `saturateTableau A` is clash-free. -/
theorem isConsistentABox_iff_not_hasClash_saturateTableau
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    IsConsistentABox A ↔ ¬ HasClash (saturateTableau A) := by
  refine ⟨fun hcons ↦ (tableauExpansion_preserves_consistency hcons
    (saturateTableau_expansion A)).2, fun hnclash ↦ ?_⟩
  have hcomp : IsCompleteTableau (saturateTableau A) :=
    ⟨saturateTableau_isSaturated A, hnclash⟩
  exact ⟨uliftInterp.{u₁, u₂, u₃, u₄, u₅, max u₁ u₃ u₄ u₅, max u₂ u₃ u₄ u₅, u₂, u₁}
      (canonicalModel (saturateTableau_expansion A).subset hcomp.1),
    uliftInterp_satisfiesABox.{u₁, u₂, u₃, u₄, u₅, max u₁ u₃ u₄ u₅, max u₂ u₃ u₄ u₅, u₂, u₁}
      (canonicalModel_satisfiesABox (saturateTableau_expansion A).subset hcomp)⟩

/-- Soundness and completeness of the tableau decision procedure: `runTableauAlgorithm A = true` if
and only if `A` is consistent. -/
theorem isConsistentABox_iff_runTableauAlgorithm
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    IsConsistentABox A ↔ runTableauAlgorithm A = true := by
  rw [isConsistentABox_iff_not_hasClash_saturateTableau, runTableauAlgorithm_eq_true_iff,
    isCompleteTableau_iff]
  exact ⟨fun h ↦ ⟨saturateTableau_isSaturated A, h⟩, fun h ↦ h.2⟩

/-- Decidability of knowledge-base consistency `(A, T)` for acyclic TBoxes `T`: `(A, T)` is
consistent if and only if `saturateTableau (leUnravelABox T hT A)` is clash-free. -/
theorem isConsistentKB_iff_not_hasClash_saturateTableau
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    IsConsistentKB ⟨A, T.toTBox⟩ ↔ ¬ HasClash (saturateTableau (leUnravelABox T hT A)) :=
  (isConsistentKB_iff_isConsistentABox_unravelABox A T hT).trans
    (isConsistentABox_iff_not_hasClash_saturateTableau (leUnravelABox T hT A))

/-- Decidability of knowledge-base consistency `(A, T)` via unravelling: for any acyclic TBox `T`,
`runTableauAlgorithm (leUnravelABox T hT A) = true` if and only if `(A, T)` is consistent. -/
theorem isConsistentKB_iff_runTableauAlgorithm
    (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (T : LETBoxOfDefs RBox RDia ConceptName) (hT : LEIsAcyclicTBox T) :
    IsConsistentKB ⟨A, T.toTBox⟩ ↔ runTableauAlgorithm (leUnravelABox T hT A) = true :=
  (isConsistentKB_iff_isConsistentABox_unravelABox A T hT).trans
    (isConsistentABox_iff_runTableauAlgorithm (leUnravelABox T hT A))

end Decidability

section FiniteModelProp

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

/-- Unconditional finite model property: every consistent $\mathrm{LE}$-$\mathcal{ALC}$ ABox `A`
admits a finite model whose object and feature domains have cardinality at most
`(objUniverse A).card + 1` and `(featUniverse A).card + 1`. -/
theorem finiteModelProperty (A : LEABox OBJ FEAT RBox RDia ConceptName)
    (hcons : IsConsistentABox A) :
    ∃ (Obj : Type (max u₁ u₃ u₄ u₅)) (Feat : Type (max u₂ u₃ u₄ u₅))
      (instObj : Fintype Obj) (instFeat : Fintype Feat)
      (M : LEInterpretation OBJ FEAT RBox RDia ConceptName),
      M.Obj = Obj ∧ M.Feat = Feat ∧ M.SatisfiesABox A ∧
      @Fintype.card Obj instObj ≤ (objUniverse A).card + 1 ∧
      @Fintype.card Feat instFeat ≤ (featUniverse A).card + 1 := by
  classical
  have hnclash : ¬ HasClash (saturateTableau A) :=
    (isConsistentABox_iff_not_hasClash_saturateTableau A).1 hcons
  exact finiteModelProperty_of_complete (saturateTableau_expansion A)
    ⟨saturateTableau_isSaturated A, hnclash⟩

end FiniteModelProp

section JointNonVacuity

/-- Joint non-vacuity witness uniting consistency, tableau saturation, canonical model extraction,
and genuine non-distributivity:
1. `example2ABox` is consistent (`IsConsistentABox example2ABox`) and accepted by
   `runTableauAlgorithm`.
2. The canonical model extracted from `saturateTableau example2ABox` satisfies `example2ABox`.
3. `EnrichedConceptFrame.diamondContext` provides a genuinely non-distributive enriched formal
   context (`∃ c₀ c₁ c₂, c₀ ⊓ (c₁ ⊔ c₂) ≠ (c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂)`) satisfying a classically
   unsatisfiable non-distributive ABox (`isConsistentABox_nonDistribWitness`), which
   `runTableauAlgorithm` likewise accepts. -/
theorem nonDistrib_consistent_and_tableau_complete :
    IsConsistentABox example2ABox ∧
    runTableauAlgorithm example2ABox = true ∧
    (∃ (hcomp : IsCompleteTableau (saturateTableau example2ABox)),
      (canonicalModel (saturateTableau_expansion example2ABox).subset hcomp.1).SatisfiesABox
        example2ABox) ∧
    (∃ c₀ c₁ c₂ : EnrichedConceptFrame.diamondContext.ComplexAlgebra,
      c₀ ⊓ (c₁ ⊔ c₂) ≠ (c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂)) ∧
    (∃ a : Fin 3,
      let A : LEABox (Fin 3) (Fin 3) Bool Bool (Fin 3) := {
        LEAssertion.pos (.objMem a ((LEConcept.atom 0).and ((LEConcept.atom 1).or (.atom 2)))),
        LEAssertion.neg (.objMem a
          (((LEConcept.atom 0).and (.atom 1)).or ((LEConcept.atom 0).and (.atom 2)))) }
      IsConsistentABox A ∧ runTableauAlgorithm A = true) := by
  have hcomp : IsCompleteTableau (saturateTableau example2ABox) := by
    obtain ⟨A', hexp, hcomp'⟩ := example2_reaches_complete
    have heq := saturateTableau_unique hexp hcomp'.1
    rw [← heq]
    exact hcomp'
  have hrun : runTableauAlgorithm example2ABox = true :=
    (runTableauAlgorithm_eq_true_iff example2ABox).2 hcomp
  have hcons : IsConsistentABox example2ABox :=
    (isConsistentABox_iff_runTableauAlgorithm example2ABox).2 hrun
  obtain ⟨a, haCons⟩ := isConsistentABox_nonDistribWitness
  exact ⟨hcons, hrun, ⟨hcomp, canonicalModel_satisfiesABox
    (saturateTableau_expansion example2ABox).subset hcomp⟩,
    EnrichedConceptFrame.diamondContext_not_distrib,
    ⟨a, haCons, (isConsistentABox_iff_runTableauAlgorithm _).1 haCons⟩⟩

/-- Sharpness counterexample showing that the hypothesis `C ∈ A'.occurringConcepts` in
`canonicalModel_truth` cannot be dropped: on the consistent ABox `example2ABox` and its complete
tableau expansion `A' = saturateTableau example2ABox`, the occurring feature `y = orig ()` lies in
the intent of the non-occurring compound concept `C = (atom .c₁).or (atom .c₁)`, whereas
`a_C I y ∉ A'`. -/
theorem canonicalModel_truth_false_without_occurringConcept :
    let A := example2ABox
    let A' := saturateTableau A
    ∃ (hcomp : IsCompleteTableau A') (C : LEConcept Unit Unit ExConcept)
      (hy : TableauFeat.orig () ∈ A'.occurringFeats),
      C ∉ A'.occurringConcepts ∧
      some ⟨.orig (), hy⟩ ∈
        (C.eval (canonicalModel (saturateTableau_expansion A).subset hcomp.1)).intent ∧
      LEAssertion.pos (.rel (.incRel (.classObj C) (.orig ()))) ∉ A' := by
  obtain ⟨hexp₀, hcomp₀⟩ := example2Completion_expansion_and_complete
  have hA'_eq : saturateTableau example2ABox = example2Completion :=
    (saturateTableau_unique hexp₀ hcomp₀.1).symm
  have hcomp : IsCompleteTableau (saturateTableau example2ABox) := hA'_eq ▸ hcomp₀
  let D : LEConcept Unit Unit ExConcept := .atom .c₁
  let C : LEConcept Unit Unit ExConcept := D.or D
  have hy_mem_A : LEAssertion.pos (.featMem () D) ∈ example2ABox :=
    example2ABox_featMem_c₁
  have hy_emb : LEAssertion.pos (.featMem (.orig ()) D) ∈ saturateTableau example2ABox :=
    (saturateTableau_expansion example2ABox).subset
      (mem_embedABox_iff.2 ⟨.pos (.featMem () D), hy_mem_A, rfl⟩)
  have hy : TableauFeat.orig () ∈ (saturateTableau example2ABox).occurringFeats :=
    LEABox.mem_occurringFeats_iff.2 ⟨_, hy_emb, by simp⟩
  have hD_occ : D ∈ (saturateTableau example2ABox).occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨D, D.self_mem_subformulas, .inr (.inl ⟨.orig (), hy_emb⟩)⟩
  have hinc_D : LEAssertion.pos (.rel (.incRel (.classObj D) (.orig ()))) ∈
      saturateTableau example2ABox :=
    hcomp.1.basicI_mem (hcomp.1.create_mem hD_occ).1 hy_emb
  have hy_in_D : some ⟨.orig (), hy⟩ ∈
      (D.eval (canonicalModel (saturateTableau_expansion example2ABox).subset hcomp.1)).intent :=
    ((canonicalModel_truth (saturateTableau_expansion example2ABox).subset hcomp.1 D
      hD_occ).2.2.2 (.orig ()) hy).2 hinc_D
  have hy_in_C : some ⟨.orig (), hy⟩ ∈
      (C.eval (canonicalModel (saturateTableau_expansion example2ABox).subset hcomp.1)).intent := by
    rw [show C = D.or D from rfl, LEConcept.eval_or, Concept.intent_sup, Set.mem_inter_iff]
    exact ⟨hy_in_D, hy_in_D⟩
  have hC_not_occ : C ∉ (saturateTableau example2ABox).occurringConcepts := by
    rw [hA'_eq, example2Completion_occurringConcepts, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton]
    rintro (h | h | h)
    · nomatch h
    · nomatch h
    · have h2 : LEConcept.atom ExConcept.c₁ = LEConcept.atom ExConcept.c₂ := (LEConcept.or.inj h).2
      nomatch h2
  have hnot_inc : LEAssertion.pos (.rel (.incRel (.classObj C) (.orig ()))) ∉
      saturateTableau example2ABox := by
    rw [hA'_eq, classObj_incRel_orig_mem_example2Completion_iff]
    intro h
    nomatch h
  exact ⟨hcomp, C, hy, hC_not_occ, hy_in_C, hnot_inc⟩

/-- Sharpness witness for Lemma 2 (`samplepaper.tex`, lines
924–926): on the consistent singleton ABox `A = { () : atom true }` (`ConceptName = Bool`) and its
complete expansion `A' = saturateTableau A`, the non-occurring atom `atom false` satisfies
`atom false ∉ A'.occurringConcepts` and neither its classifying object `a_{atom false}` nor its
classifying feature `x_{atom false}` appears in `A'` (`CanonicalObj A'` or `CanonicalFeat A'`),
so the occurrence hypothesis `LEConcept.atom D ∈ A'.occurringConcepts` in
`canonical_ofAttribute_atom_eq_ofObject` is strictly necessary. -/
theorem canonical_classInds_absent_of_not_occurringAtom :
    let A : LEABox Unit Unit Unit Unit Bool := { .pos (.objMem () (.atom true)) }
    let A' := saturateTableau A
    IsCompleteTableau A' ∧
    LEConcept.atom false ∉ A'.occurringConcepts ∧
    TableauObj.classObj (.atom false) ∉ A'.occurringObjs ∧
    TableauFeat.classFeat (.atom false) ∉ A'.occurringFeats := by
  dsimp only
  let A₀ : LEABox Unit Unit Unit Unit Bool := { .pos (.objMem () (.atom true)) }
  have hcons : IsConsistentABox A₀ := by
    let r : Unit → Unit → Prop := fun _ _ ↦ True
    have h1 : ∀ x, lowerPolar r {x} = Set.univ := fun _ ↦ by ext; simp [r]
    have h2 : ∀ a, upperPolar r {a} = Set.univ := fun _ ↦ by ext; simp [r]
    have hunivE : Order.IsExtent r Set.univ := by
      rw [← h1 ()]; exact Order.isExtent_lowerPolar
    have hunivI : Order.IsIntent r Set.univ := by
      rw [← h2 ()]; exact Order.isIntent_upperPolar
    refine ⟨⟨Unit, Unit,
      { I := r
        rBox := fun _ ↦ r
        rDia := fun _ ↦ r
        compatBox := fun _ ↦
          ⟨fun x ↦ by rw [h1 x]; exact hunivE,
           fun a ↦ by rw [h2 a]; exact hunivI⟩
        compatDia := fun _ ↦
          ⟨fun a ↦ by rw [h1 a]; exact hunivI,
           fun x ↦ by rw [h2 x]; exact hunivE⟩ },
      fun _ ↦ (), fun _ ↦ (), fun _ ↦ ⊤⟩, fun φ hφ ↦ ?_⟩
    simp only [A₀, Finset.mem_singleton] at hφ
    subst hφ
    simp [LEInterpretation.satisfiesAssertion_pos, LEInterpretation.satisfiesPosAssertion_objMem]
  have hcomp : IsCompleteTableau (saturateTableau A₀) :=
    (runTableauAlgorithm_eq_true_iff A₀).1 ((isConsistentABox_iff_runTableauAlgorithm A₀).1 hcons)
  let cT : LEConcept Unit Unit Bool := .atom true
  let S : TableauABox Unit Unit Unit Unit Bool :=
    { .pos (.objMem (.orig ()) cT),
      .pos (.objMem (.classObj cT) cT),
      .pos (.featMem (.classFeat cT) cT),
      .pos (.rel (.incRel (.classObj cT) (.classFeat cT))),
      .pos (.rel (.incRel (.orig ()) (.classFeat cT))) }
  have hS_occ : ∀ C ∈ S.occurringConcepts, C = cT := by
    intro C hC
    rw [LEABox.mem_occurringConcepts_iff] at hC
    rcases hC with ⟨C₀, hsub, hmem⟩
    have hC₀ : C₀ = cT := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ <;>
        (rcases hm with hm | hm | hm | hm | hm <;> cases hm <;> rfl)
    subst hC₀
    simpa [cT] using hsub
  have hexpS : TableauExpansion (embedABox A₀) S := by
    have h0 : embedABox A₀ = {.pos (.objMem (.orig ()) cT)} := by
      rw [show A₀ = {.pos (.objMem () cT)} from rfl, embedABox_singleton]; rfl
    rw [h0]
    have h1 : TableauRuleApplies
        ({.pos (.objMem (.orig ()) cT)} : TableauABox Unit Unit Unit Unit Bool)
        {.pos (.objMem (.classObj cT) cT), .pos (.featMem (.classFeat cT) cT)} :=
      .create cT (LEABox.mem_occurringConcepts_iff.2 ⟨cT, cT.self_mem_subformulas,
        .inl ⟨.orig (), Finset.mem_singleton_self _⟩⟩)
    have h2 : TableauRuleApplies
        (({.pos (.objMem (.orig ()) cT)} : TableauABox Unit Unit Unit Unit Bool) ∪
          {.pos (.objMem (.classObj cT) cT), .pos (.featMem (.classFeat cT) cT)})
        {.pos (.rel (.incRel (.classObj cT) (.classFeat cT)))} :=
      .basicI (.classObj cT) (.classFeat cT) cT (by simp) (by simp)
    have h3 : TableauRuleApplies
        ((({.pos (.objMem (.orig ()) cT)} : TableauABox Unit Unit Unit Unit Bool) ∪
          {.pos (.objMem (.classObj cT) cT), .pos (.featMem (.classFeat cT) cT)}) ∪
          {.pos (.rel (.incRel (.classObj cT) (.classFeat cT)))})
        {.pos (.rel (.incRel (.orig ()) (.classFeat cT)))} :=
      .basicI (.orig ()) (.classFeat cT) cT (by simp) (by simp)
    have hfin :
        ((({.pos (.objMem (.orig ()) cT)} ∪
          {.pos (.objMem (.classObj cT) cT), .pos (.featMem (.classFeat cT) cT)}) ∪
          {.pos (.rel (.incRel (.classObj cT) (.classFeat cT)))}) ∪
          {.pos (.rel (.incRel (.orig ()) (.classFeat cT)))}) = S := by
      ext φ
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← hfin]
    exact ((tableauExpansion_step h1).tail ⟨_, h2, rfl⟩).tail ⟨_, h3, rfl⟩
  have hsatS : IsSaturated S := by
    intro added hrule
    cases hrule with
    | create C hC =>
      have hCeq : C = cT := hS_occ C hC
      subst hCeq
      intro ψ hψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hψ
      rcases hψ with rfl | rfl <;> simp [S]
    | basicI b y C hb hy =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb hy
      rcases hy with hy | hy | hy | hy | hy <;> cases hy
      rcases hb with hb | hb | hb | hb | hb <;> cases hb <;>
        (intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp [S])
    | andObj b C₁ C₂ h =>
      simp [S] at h
    | orFeat y C₁ C₂ h =>
      simp [S] at h
    | compatBoxFeat b r y h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hu := congrArg TableauFeat.unBox? h.2
        rw [(TableauFeat.unBox?_eq_some_iff _ _ _).2 rfl, TableauFeat.unBox?_classFeat_atom] at hu
        cases hu
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hu := congrArg TableauFeat.unBox? h.2
        rw [(TableauFeat.unBox?_eq_some_iff _ _ _).2 rfl, TableauFeat.unBox?_classFeat_atom] at hu
        cases hu
    | compatDiaFeat b r y h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauFeat.boxBlack_ne_classFeat r y cT h.2)
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauFeat.boxBlack_ne_classFeat r y cT h.2)
    | boxRule b r C y hb _ =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h | h | h | h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.objMem.injEq, cT] at h; cases h.2
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.objMem.injEq, cT] at h; cases h.2
      · cases h
      · cases h
      · cases h
    | diaRule y r C b hy _ =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h | h | h | h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.featMem.injEq, cT] at h; cases h.2
      · cases h
      · cases h
    | compatDiaObj r b y h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hu := congrArg TableauObj.unDia? h.1
        rw [TableauObj.unDia?_dia, TableauObj.unDia?_classObj_atom] at hu
        cases hu
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauObj.dia_ne_orig r b () h.1)
    | compatBoxObj r b y h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauObj.diaBlack_ne_classObj r b cT h.1)
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauObj.diaBlack_ne_orig r b () h.1)
    | andObjInv b C₁ C₂ _ _ h₃ =>
      exact absurd (hS_occ _ h₃) (by simp [cT])
    | orFeatInv y C₁ C₂ _ _ h₃ =>
      exact absurd (hS_occ _ h₃) (by simp [cT])
    | adjBox b r y h =>
      simp [S] at h
    | adjDia y r b h =>
      simp [S] at h
    | negObj b C h =>
      simp [S] at h
    | negFeat y C h =>
      simp [S] at h
    | appendFeat b C h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hC : C = cT := TableauFeat.classFeat_inj.1 h.2
        rcases h with ⟨rfl, _⟩
        subst hC
        intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp [S]
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hC : C = cT := TableauFeat.classFeat_inj.1 h.2
        rcases h with ⟨rfl, _⟩
        subst hC
        intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp [S]
    | appendObj C y h =>
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h
      · cases h
      · cases h
      · cases h
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        have hC : C = cT := TableauObj.classObj_inj.1 h.1
        rcases h with ⟨_, rfl⟩
        subst hC
        intro ψ hψ; simp only [Finset.mem_singleton] at hψ; subst hψ; simp [S]
      · simp only [LEAssertion.pos.injEq, LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq] at h
        exact False.elim (TableauObj.classObj_ne_orig C () h.1)
  have hA'_eq : saturateTableau A₀ = S := (saturateTableau_unique hexpS hsatS).symm
  rw [show saturateTableau {LEAssertion.pos (.objMem () (.atom true))} = S from hA'_eq]
  refine ⟨hA'_eq ▸ hcomp, ?_, ?_, ?_⟩
  · intro h
    exact absurd (hS_occ _ h) (by simp [cT])
  · rw [LEABox.mem_occurringObjs_iff]
    rintro ⟨φ, hφ, hobj⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl <;> simp [cT] at hobj
  · rw [LEABox.mem_occurringFeats_iff]
    rintro ⟨φ, hφ, hfeat⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl <;> simp [cT] at hfeat

end JointNonVacuity

end

end Papers.arxiv_2307_09561

