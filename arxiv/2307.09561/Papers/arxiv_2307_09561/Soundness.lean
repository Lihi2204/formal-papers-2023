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

public import Papers.arxiv_2307_09561.TableauUniverse
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Soundness of the Tableaux Calculus

Constructs from any complete (saturated and clash-free) tableau expansion `A'` of `embedABox A`
the canonical enriched formal context over occurring tableau constants plus an isolated top object
`a_⊤` (`none`) and isolated bottom feature `x_⊥` (`none`), proves atomic-concept polar equality,
$I$-compatibility of all canonical box and diamond relations, the canonical-model truth lemma,
soundness of complete tableaux for ABox consistency, and explicit finite-model cardinality bounds.

## Main declarations

- `CanonicalObj`, `CanonicalFeat`, `canonicalI`, `canonicalRBox`, `canonicalRDia`: canonical
  relational structure built from occurring tableau individuals plus isolated `a_⊤` (`none`) and
  `x_⊥` (`none`).
- `canonical_ofAttribute_atom_eq_ofObject`, `canonicalConceptVal`: atomic-concept polar equality
  `Concept.ofAttribute (canonicalI A') x_D = Concept.ofObject (canonicalI A') a_D` and valuation.
- `canonicalI_isICompatibleBox`, `canonicalI_isICompatibleDia`, `canonicalFrame`,
  `canonicalModel`: $I$-compatibility of canonical relations and the canonical
  $\mathrm{LE}$-$\mathcal{ALC}$ model.
- `canonicalModel_truth`: truth lemma characterizing concept extents and intents in
  `canonicalModel` via incidence assertions `b I x_C` and `a_C I y` in `A'`.
- `canonicalModel_satisfiesABox`: soundness of complete tableaux for ABox satisfaction.
- `finiteModelProperty_of_complete`: finite model existence with explicit cardinality bounds from
  any complete tableau expansion.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 4.2 (lines 919–1098): Lemma 2 (lines 924–932),
  Lemma 3 (lines 1028–1037), Lemma 4 (lines 1041–1075), Theorem 2 (lines 1078–1090), and Finite
  Model Property Corollary (lines 1093–1098).

## Formalization Notes

- In Lemma 2 (`samplepaper.tex`, lines 924–926), the statement
  writes $x_D^{\downarrow\uparrow} = a_D^\uparrow$ and $a_D^{\uparrow\downarrow} = x_D^\downarrow$
  "for any $D \in \mathcal{C}$", whereas the canonical domain (`lines 921–922`) contains $a_D$ and
  $x_D$ only for atomic concepts occurring in $\overline{\mathcal{A}}$. Accordingly,
  `canonical_ofAttribute_atom_eq_ofObject` includes `hD : LEConcept.atom D ∈ A'.occurringConcepts`
  (automatically discharged in `canonicalModel_truth` and `canonicalModel_satisfiesABox`).
- In Lemma 4 (`samplepaper.tex`, lines 1041–1046), the statement
  quantifies over "any concept $C$ and individuals $b, y$ occurring in $\mathcal{A}$", whereas the
  proof (`line 1056`: "As $C_1 \wedge C_2$ appears in $\overline{\mathcal{A}}$, by rule
  $\wedge_A^{-1}$...") requires `C ∈ A'.occurringConcepts` and applies to all `b ∈ A'.occurringObjs`
  and `y ∈ A'.occurringFeats` in $\overline{\mathcal{A}}$. `canonicalModel_truth` records these
  sharp hypotheses, which `canonicalModel_satisfiesABox` discharges automatically; see
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2307_09561

open Order NonClassical

public section

universe u₁ u₂ u₃ u₄ u₅

section CanonicalStructure

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

/-- Object domain of the canonical model for a tableau ABox `A'`, adjoining a fresh isolated object
`none` unrelated to every feature. -/
abbrev CanonicalObj (A' : TableauABox OBJ FEAT RBox RDia ConceptName) : Type _ :=
  Option { b : TableauObj OBJ RBox RDia ConceptName // b ∈ A'.occurringObjs }

/-- Feature domain of the canonical model for a tableau ABox `A'`, adjoining a fresh isolated
feature `none` unrelated to every object. -/
abbrev CanonicalFeat (A' : TableauABox OBJ FEAT RBox RDia ConceptName) : Type _ :=
  Option { y : TableauFeat FEAT RBox RDia ConceptName // y ∈ A'.occurringFeats }

/-- Canonical incidence relation `I` on `CanonicalObj A' × CanonicalFeat A'`. -/
@[expose] def canonicalI (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    CanonicalObj A' → CanonicalFeat A' → Prop
  | some b, some y => LEAssertion.pos (.rel (.incRel b.1 y.1)) ∈ A'
  | _, _ => False

/-- Canonical necessity accessibility relation `R_□^r` on `CanonicalObj A' × CanonicalFeat A'`. -/
@[expose] def canonicalRBox (A' : TableauABox OBJ FEAT RBox RDia ConceptName) (r : RBox) :
    CanonicalObj A' → CanonicalFeat A' → Prop
  | some b, some y => LEAssertion.pos (.rel (.boxRel b.1 r y.1)) ∈ A'
  | _, _ => False

/-- Canonical possibility accessibility relation `R_◇^r` on `CanonicalFeat A' × CanonicalObj A'`. -/
@[expose] def canonicalRDia (A' : TableauABox OBJ FEAT RBox RDia ConceptName) (r : RDia) :
    CanonicalFeat A' → CanonicalObj A' → Prop
  | some y, some b => LEAssertion.pos (.rel (.diaRel y.1 r b.1)) ∈ A'
  | _, _ => False

@[simp] theorem canonicalI_none_left (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (u : CanonicalFeat A') : canonicalI A' none u = False := rfl

@[simp] theorem canonicalI_none_right (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (a : CanonicalObj A') : canonicalI A' a none = False := by
  cases a <;> rfl

@[simp] theorem canonicalI_some_some (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (b : { b : TableauObj OBJ RBox RDia ConceptName // b ∈ A'.occurringObjs })
    (y : { y : TableauFeat FEAT RBox RDia ConceptName // y ∈ A'.occurringFeats }) :
    canonicalI A' (some b) (some y) ↔ LEAssertion.pos (.rel (.incRel b.1 y.1)) ∈ A' := Iff.rfl

@[simp] theorem canonicalRBox_none_left (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (u : CanonicalFeat A') : canonicalRBox A' r none u = False := rfl

@[simp] theorem canonicalRBox_none_right (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RBox) (a : CanonicalObj A') : canonicalRBox A' r a none = False := by
  cases a <;> rfl

@[simp] theorem canonicalRBox_some_some (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RBox)
    (b : { b : TableauObj OBJ RBox RDia ConceptName // b ∈ A'.occurringObjs })
    (y : { y : TableauFeat FEAT RBox RDia ConceptName // y ∈ A'.occurringFeats }) :
    canonicalRBox A' r (some b) (some y) ↔
      LEAssertion.pos (.rel (.boxRel b.1 r y.1)) ∈ A' := Iff.rfl

@[simp] theorem canonicalRDia_none_left (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (a : CanonicalObj A') : canonicalRDia A' r none a = False := rfl

@[simp] theorem canonicalRDia_none_right (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RDia) (u : CanonicalFeat A') : canonicalRDia A' r u none = False := by
  cases u <;> rfl

@[simp] theorem canonicalRDia_some_some (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (r : RDia)
    (y : { y : TableauFeat FEAT RBox RDia ConceptName // y ∈ A'.occurringFeats })
    (b : { b : TableauObj OBJ RBox RDia ConceptName // b ∈ A'.occurringObjs }) :
    canonicalRDia A' r (some y) (some b) ↔
      LEAssertion.pos (.rel (.diaRel y.1 r b.1)) ∈ A' := Iff.rfl

private lemma lowerPolar_canonicalI_univ_eq_empty
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    lowerPolar (canonicalI A') (Set.univ : Set (CanonicalFeat A')) = ∅ := by
  ext a
  simp only [mem_lowerPolar_iff, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
    iff_false]
  intro h
  exact (canonicalI_none_right A' a).mp (@h none)

private lemma upperPolar_canonicalI_univ_eq_empty
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    upperPolar (canonicalI A') (Set.univ : Set (CanonicalObj A')) = ∅ := by
  ext u
  simp only [mem_upperPolar_iff, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
    iff_false]
  intro h
  exact @h none

private lemma isExtent_empty_canonicalI (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    Order.IsExtent (canonicalI A') ∅ := by
  rw [← lowerPolar_canonicalI_univ_eq_empty A']
  exact Order.isExtent_lowerPolar

private lemma isIntent_empty_canonicalI (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    Order.IsIntent (canonicalI A') ∅ := by
  rw [← upperPolar_canonicalI_univ_eq_empty A']
  exact Order.isIntent_upperPolar

/-- In a saturated tableau `A'`, for every atomic concept `D` occurring in `A'`, the
attribute-generated concept `Concept.ofAttribute (canonicalI A') x_D` and the object-generated
concept `Concept.ofObject (canonicalI A') a_D` coincide. -/
theorem canonical_ofAttribute_atom_eq_ofObject
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {D : ConceptName}
    (hD : LEConcept.atom D ∈ A'.occurringConcepts) :
    let hb : TableauObj.classObj (.atom D) ∈ A'.occurringObjs :=
      LEABox.mem_occurringObjs_iff.2 ⟨_, (hsat.create_mem hD).1, by simp⟩
    let hy : TableauFeat.classFeat (.atom D) ∈ A'.occurringFeats :=
      LEABox.mem_occurringFeats_iff.2 ⟨_, (hsat.create_mem hD).2, by simp⟩
    Concept.ofAttribute (canonicalI A') (some ⟨.classFeat (.atom D), hy⟩) =
      Concept.ofObject (canonicalI A') (some ⟨.classObj (.atom D), hb⟩) := by
  intro hb hy
  have hinc : LEAssertion.pos
      (.rel (.incRel (.classObj (.atom D)) (.classFeat (.atom D)))) ∈ A' :=
    hsat.basicI_mem (hsat.create_mem hD).1 (hsat.create_mem hD).2
  ext a
  change a ∈ lowerPolar (canonicalI A') {some ⟨.classFeat (.atom D), hy⟩} ↔
    a ∈ lowerPolar (canonicalI A') (upperPolar (canonicalI A') {some ⟨.classObj (.atom D), hb⟩})
  simp only [mem_lowerPolar_iff, Set.mem_singleton_iff, forall_eq, upperPolar_singleton_eq,
    Set.mem_ofPred_eq]
  refine ⟨fun ha u hu ↦ ?_, fun ha ↦ @ha _ hinc⟩
  rcases a with _ | ⟨b, hb'⟩
  · exact absurd ha (by simp)
  rcases u with _ | ⟨y, hy'⟩
  · exact absurd hu (by simp)
  simp only [canonicalI_some_some] at ha hu ⊢
  exact hsat.basicI_mem (hsat.appendFeat_mem ha) (hsat.appendObj_mem hu)

/-- Canonical valuation of atomic concepts in `Concept (CanonicalObj A') (CanonicalFeat A')
(canonicalI A')`, mapping `D` to `(x_D^↓, a_D^↑)` when `x_D ∈ A'.occurringFeats` and to `⊥`
otherwise. -/
def canonicalConceptVal
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) (D : ConceptName) :
    Concept (CanonicalObj A') (CanonicalFeat A') (canonicalI A') :=
  if hy : TableauFeat.classFeat (.atom D) ∈ A'.occurringFeats then
    Concept.ofAttribute (canonicalI A') (some ⟨.classFeat (.atom D), hy⟩)
  else ⊥

theorem canonicalConceptVal_extent_of_mem
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {D : ConceptName}
    (hD : LEConcept.atom D ∈ A'.occurringConcepts) :
    (canonicalConceptVal A' D).extent =
      lowerPolar (canonicalI A')
        {some ⟨.classFeat (.atom D),
          LEABox.mem_occurringFeats_iff.2 ⟨_, (hsat.create_mem hD).2, by simp⟩⟩} := by
  have hy : TableauFeat.classFeat (.atom D) ∈ A'.occurringFeats :=
    LEABox.mem_occurringFeats_iff.2 ⟨_, (hsat.create_mem hD).2, by simp⟩
  dsimp only [canonicalConceptVal]
  rw [dite_eq_left hy]
  rfl

theorem canonicalConceptVal_intent_of_mem
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {D : ConceptName}
    (hD : LEConcept.atom D ∈ A'.occurringConcepts) :
    (canonicalConceptVal A' D).intent =
      upperPolar (canonicalI A')
        {some ⟨.classObj (.atom D),
          LEABox.mem_occurringObjs_iff.2 ⟨_, (hsat.create_mem hD).1, by simp⟩⟩} := by
  have hy : TableauFeat.classFeat (.atom D) ∈ A'.occurringFeats :=
    LEABox.mem_occurringFeats_iff.2 ⟨_, (hsat.create_mem hD).2, by simp⟩
  dsimp only [canonicalConceptVal]
  rw [dite_eq_left hy]
  exact congrArg Concept.intent (canonical_ofAttribute_atom_eq_ofObject hsat hD)

/-- Every canonical necessity relation `canonicalRBox A' r` is `canonicalI A'`-compatible whenever
`A'` is saturated. -/
theorem canonicalI_isICompatibleBox
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') (r : RBox) :
    Concept.IsICompatibleBox (canonicalI A') (canonicalRBox A' r) := by
  refine ⟨fun u ↦ ?_, fun a ↦ ?_⟩
  · rcases u with _ | ⟨y, hy⟩
    · have hemp : lowerPolar (canonicalRBox A' r) ({none} : Set (CanonicalFeat A')) = ∅ := by
        ext v; simp
      rw [hemp]
      exact isExtent_empty_canonicalI A'
    · by_cases hyBox : y.box r ∈ A'.occurringFeats
      · have heq : lowerPolar (canonicalRBox A' r) {some ⟨y, hy⟩} =
            lowerPolar (canonicalI A') {some ⟨y.box r, hyBox⟩} := by
          ext v
          rcases v with _ | ⟨b, hb⟩
          · simp
          · simp only [lowerPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRBox_some_some,
              canonicalI_some_some]
            exact ⟨fun h ↦ (hsat.adjBox_mem h).2, fun h ↦ hsat.compatBoxFeat_mem h⟩
        rw [heq]
        exact (Concept.ofAttribute (canonicalI A') (some ⟨y.box r, hyBox⟩)).isExtent_extent
      · have hemp : lowerPolar (canonicalRBox A' r) {some ⟨y, hy⟩} = ∅ := by
          ext v
          rcases v with _ | ⟨b, hb⟩
          · simp
          · simp only [lowerPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRBox_some_some,
              Set.mem_empty_iff_false, iff_false]
            intro h
            have hinc := (hsat.adjBox_mem h).2
            exact hyBox (LEABox.mem_occurringFeats_iff.2 ⟨_, hinc, by simp⟩)
        rw [hemp]
        exact isExtent_empty_canonicalI A'
  · rcases a with _ | ⟨b, hb⟩
    · have hemp : upperPolar (canonicalRBox A' r) ({none} : Set (CanonicalObj A')) = ∅ := by
        ext v; simp
      rw [hemp]
      exact isIntent_empty_canonicalI A'
    · by_cases hbDia : b.diaBlack r ∈ A'.occurringObjs
      · have heq : upperPolar (canonicalRBox A' r) {some ⟨b, hb⟩} =
            upperPolar (canonicalI A') {some ⟨b.diaBlack r, hbDia⟩} := by
          ext v
          rcases v with _ | ⟨y, hy⟩
          · simp
          · simp only [upperPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRBox_some_some,
              canonicalI_some_some]
            exact ⟨fun h ↦ (hsat.adjBox_mem h).1, fun h ↦ hsat.compatBoxObj_mem h⟩
        rw [heq]
        exact (Concept.ofObject (canonicalI A') (some ⟨b.diaBlack r, hbDia⟩)).isIntent_intent
      · have hemp : upperPolar (canonicalRBox A' r) {some ⟨b, hb⟩} = ∅ := by
          ext v
          rcases v with _ | ⟨y, hy⟩
          · simp
          · simp only [upperPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRBox_some_some,
              Set.mem_empty_iff_false, iff_false]
            intro h
            have hinc := (hsat.adjBox_mem h).1
            exact hbDia (LEABox.mem_occurringObjs_iff.2 ⟨_, hinc, by simp⟩)
        rw [hemp]
        exact isIntent_empty_canonicalI A'

/-- Every canonical possibility relation `canonicalRDia A' r` is `canonicalI A'`-compatible
whenever `A'` is saturated. -/
theorem canonicalI_isICompatibleDia
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') (r : RDia) :
    Concept.IsICompatibleDia (canonicalI A') (canonicalRDia A' r) := by
  refine ⟨fun a ↦ ?_, fun u ↦ ?_⟩
  · rcases a with _ | ⟨b, hb⟩
    · have hemp : lowerPolar (canonicalRDia A' r) ({none} : Set (CanonicalObj A')) = ∅ := by
        ext v; simp
      rw [hemp]
      exact isIntent_empty_canonicalI A'
    · by_cases hbDia : b.dia r ∈ A'.occurringObjs
      · have heq : lowerPolar (canonicalRDia A' r) {some ⟨b, hb⟩} =
            upperPolar (canonicalI A') {some ⟨b.dia r, hbDia⟩} := by
          ext v
          rcases v with _ | ⟨y, hy⟩
          · simp
          · simp only [lowerPolar_singleton_eq, upperPolar_singleton_eq, Set.mem_ofPred_eq,
              canonicalRDia_some_some, canonicalI_some_some]
            exact ⟨fun h ↦ (hsat.adjDia_mem h).1, fun h ↦ hsat.compatDiaObj_mem h⟩
        rw [heq]
        exact (Concept.ofObject (canonicalI A') (some ⟨b.dia r, hbDia⟩)).isIntent_intent
      · have hemp : lowerPolar (canonicalRDia A' r) {some ⟨b, hb⟩} = ∅ := by
          ext v
          rcases v with _ | ⟨y, hy⟩
          · simp
          · simp only [lowerPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRDia_some_some,
              Set.mem_empty_iff_false, iff_false]
            intro h
            have hinc := (hsat.adjDia_mem h).1
            exact hbDia (LEABox.mem_occurringObjs_iff.2 ⟨_, hinc, by simp⟩)
        rw [hemp]
        exact isIntent_empty_canonicalI A'
  · rcases u with _ | ⟨y, hy⟩
    · have hemp : upperPolar (canonicalRDia A' r) ({none} : Set (CanonicalFeat A')) = ∅ := by
        ext v; simp
      rw [hemp]
      exact isExtent_empty_canonicalI A'
    · by_cases hyBox : y.boxBlack r ∈ A'.occurringFeats
      · have heq : upperPolar (canonicalRDia A' r) {some ⟨y, hy⟩} =
            lowerPolar (canonicalI A') {some ⟨y.boxBlack r, hyBox⟩} := by
          ext v
          rcases v with _ | ⟨b, hb⟩
          · simp
          · simp only [upperPolar_singleton_eq, lowerPolar_singleton_eq, Set.mem_ofPred_eq,
              canonicalRDia_some_some, canonicalI_some_some]
            exact ⟨fun h ↦ (hsat.adjDia_mem h).2, fun h ↦ hsat.compatDiaFeat_mem h⟩
        rw [heq]
        exact (Concept.ofAttribute (canonicalI A') (some ⟨y.boxBlack r, hyBox⟩)).isExtent_extent
      · have hemp : upperPolar (canonicalRDia A' r) {some ⟨y, hy⟩} = ∅ := by
          ext v
          rcases v with _ | ⟨b, hb⟩
          · simp
          · simp only [upperPolar_singleton_eq, Set.mem_ofPred_eq, canonicalRDia_some_some,
              Set.mem_empty_iff_false, iff_false]
            intro h
            have hinc := (hsat.adjDia_mem h).2
            exact hyBox (LEABox.mem_occurringFeats_iff.2 ⟨_, hinc, by simp⟩)
        rw [hemp]
        exact isExtent_empty_canonicalI A'

/-- Canonical enriched concept frame `𝔽 = (CanonicalObj A', CanonicalFeat A', canonicalI A',
canonicalRBox A', canonicalRDia A')` associated with a saturated tableau `A'`. -/
@[reducible, expose] def canonicalFrame {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') :
    EnrichedConceptFrame (CanonicalObj A') (CanonicalFeat A') RBox RDia where
  I := canonicalI A'
  rBox := canonicalRBox A'
  rDia := canonicalRDia A'
  compatBox := canonicalI_isICompatibleBox hsat
  compatDia := canonicalI_isICompatibleDia hsat

/-- Every initial object name occurring in `A` also occurs (as `.orig a`) in any superset `A'`
of `embedABox A`. -/
lemma orig_mem_occurringObjs_of_embed_subset
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') {a : OBJ} (ha : a ∈ A.occurringObjs) :
    TableauObj.orig a ∈ A'.occurringObjs := by
  rw [LEABox.mem_occurringObjs_iff] at ha ⊢
  obtain ⟨φ, hφ, haφ⟩ := ha
  refine ⟨embedAssertion φ, hsub (mem_embedABox_iff.2 ⟨φ, hφ, rfl⟩), ?_⟩
  rcases φ with (⟨β⟩ | ⟨a₀, C⟩ | ⟨x₀, C⟩) | (⟨β⟩ | ⟨a₀, C⟩ | ⟨x₀, C⟩)
  · rcases β with ⟨a₀, r, x₀⟩ | ⟨x₀, r, a₀⟩ | ⟨a₀, x₀⟩
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEAssertion.objs_pos_boxRel, Finset.mem_singleton, TableauObj.orig_inj] at haφ ⊢
      exact haφ
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEAssertion.objs_pos_diaRel, Finset.mem_singleton, TableauObj.orig_inj] at haφ ⊢
      exact haφ
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_incRel,
        LEAssertion.objs_pos_incRel, Finset.mem_singleton, TableauObj.orig_inj] at haφ ⊢
      exact haφ
  · simp only [embedAssertion_pos, embedPosAssertion_objMem, LEAssertion.objs_pos_objMem,
      Finset.mem_singleton, TableauObj.orig_inj] at haφ ⊢
    exact haφ
  · simp only [LEAssertion.objs_pos_featMem, Finset.notMem_empty] at haφ
  · rcases β with ⟨a₀, r, x₀⟩ | ⟨x₀, r, a₀⟩ | ⟨a₀, x₀⟩
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEAssertion.objs_neg, LEAssertion.objs_pos_boxRel, Finset.mem_singleton,
        TableauObj.orig_inj] at haφ ⊢
      exact haφ
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEAssertion.objs_neg, LEAssertion.objs_pos_diaRel, Finset.mem_singleton,
        TableauObj.orig_inj] at haφ ⊢
      exact haφ
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_incRel,
        LEAssertion.objs_neg, LEAssertion.objs_pos_incRel, Finset.mem_singleton,
        TableauObj.orig_inj] at haφ ⊢
      exact haφ
  · simp only [embedAssertion_neg, embedPosAssertion_objMem, LEAssertion.objs_neg,
      LEAssertion.objs_pos_objMem, Finset.mem_singleton, TableauObj.orig_inj] at haφ ⊢
    exact haφ
  · simp only [LEAssertion.objs_neg, LEAssertion.objs_pos_featMem, Finset.notMem_empty] at haφ

/-- Every initial feature name occurring in `A` also occurs (as `.orig x`) in any superset `A'`
of `embedABox A`. -/
lemma orig_mem_occurringFeats_of_embed_subset
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') {x : FEAT} (hx : x ∈ A.occurringFeats) :
    TableauFeat.orig x ∈ A'.occurringFeats := by
  rw [LEABox.mem_occurringFeats_iff] at hx ⊢
  obtain ⟨φ, hφ, hxφ⟩ := hx
  refine ⟨embedAssertion φ, hsub (mem_embedABox_iff.2 ⟨φ, hφ, rfl⟩), ?_⟩
  rcases φ with (⟨β⟩ | ⟨a₀, C⟩ | ⟨x₀, C⟩) | (⟨β⟩ | ⟨a₀, C⟩ | ⟨x₀, C⟩)
  · rcases β with ⟨a₀, r, x₀⟩ | ⟨x₀, r, a₀⟩ | ⟨a₀, x₀⟩
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEAssertion.feats_pos_boxRel, Finset.mem_singleton, TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEAssertion.feats_pos_diaRel, Finset.mem_singleton, TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
    · simp only [embedAssertion_pos, embedPosAssertion_rel, embedRelTerm_incRel,
        LEAssertion.feats_pos_incRel, Finset.mem_singleton, TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
  · simp only [LEAssertion.feats_pos_objMem, Finset.notMem_empty] at hxφ
  · simp only [embedAssertion_pos, embedPosAssertion_featMem, LEAssertion.feats_pos_featMem,
      Finset.mem_singleton, TableauFeat.orig_inj] at hxφ ⊢
    exact hxφ
  · rcases β with ⟨a₀, r, x₀⟩ | ⟨x₀, r, a₀⟩ | ⟨a₀, x₀⟩
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_boxRel,
        LEAssertion.feats_neg, LEAssertion.feats_pos_boxRel, Finset.mem_singleton,
        TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_diaRel,
        LEAssertion.feats_neg, LEAssertion.feats_pos_diaRel, Finset.mem_singleton,
        TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
    · simp only [embedAssertion_neg, embedPosAssertion_rel, embedRelTerm_incRel,
        LEAssertion.feats_neg, LEAssertion.feats_pos_incRel, Finset.mem_singleton,
        TableauFeat.orig_inj] at hxφ ⊢
      exact hxφ
  · simp only [LEAssertion.feats_neg, LEAssertion.feats_pos_objMem, Finset.notMem_empty] at hxφ
  · simp only [embedAssertion_neg, embedPosAssertion_featMem, LEAssertion.feats_neg,
      LEAssertion.feats_pos_featMem, Finset.mem_singleton, TableauFeat.orig_inj] at hxφ ⊢
    exact hxφ

/-- Canonical $\mathrm{LE}$-$\mathcal{ALC}$ interpretation `M = (𝔽, ·^I)` for a saturated tableau
expansion `A'` of `embedABox A`, interpreting initial object names `a` via `TableauObj.orig a`
and initial feature names `x` via `TableauFeat.orig x`. -/
@[reducible, expose] def canonicalModel {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') (hsat : IsSaturated A') :
    LEInterpretation OBJ FEAT RBox RDia ConceptName where
  Obj := CanonicalObj A'
  Feat := CanonicalFeat A'
  frame := canonicalFrame hsat
  objVal a :=
    if ha : a ∈ A.occurringObjs then
      some ⟨.orig a, orig_mem_occurringObjs_of_embed_subset hsub ha⟩
    else none
  featVal x :=
    if hx : x ∈ A.occurringFeats then
      some ⟨.orig x, orig_mem_occurringFeats_of_embed_subset hsub hx⟩
    else none
  conceptVal := canonicalConceptVal A'

theorem canonicalModel_objVal_of_mem {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') (hsat : IsSaturated A') {a : OBJ} (ha : a ∈ A.occurringObjs) :
    (canonicalModel hsub hsat).objVal a =
      some ⟨.orig a, orig_mem_occurringObjs_of_embed_subset hsub ha⟩ := by
  dsimp only [canonicalModel]
  exact dite_eq_left ha

theorem canonicalModel_featVal_of_mem {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') (hsat : IsSaturated A') {x : FEAT} (hx : x ∈ A.occurringFeats) :
    (canonicalModel hsub hsat).featVal x =
      some ⟨.orig x, orig_mem_occurringFeats_of_embed_subset hsub hx⟩ := by
  dsimp only [canonicalModel]
  exact dite_eq_left hx

end CanonicalStructure

section SubformulaClosure

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]

private lemma occurringConcepts_subformulas_closed
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    {C C' : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) (hsub : C' ∈ C.subformulas) :
    C' ∈ A'.occurringConcepts := by
  rw [LEABox.mem_occurringConcepts_iff] at hC ⊢
  rcases hC with ⟨C₀, hC₀, hmem⟩
  exact ⟨C₀, LEConcept.mem_subformulas_trans hsub hC₀, hmem⟩

end SubformulaClosure

section TruthLemmaAndSoundness

variable {OBJ : Type u₁} {FEAT : Type u₂} {RBox : Type u₃} {RDia : Type u₄}
  {ConceptName : Type u₅}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

private lemma classObj_mem_occurringObjs_of_concept
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) :
    TableauObj.classObj C ∈ A'.occurringObjs :=
  LEABox.mem_occurringObjs_iff.2 ⟨_, (hsat.create_mem hC).1, by simp⟩

private lemma classFeat_mem_occurringFeats_of_concept
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) :
    TableauFeat.classFeat C ∈ A'.occurringFeats :=
  LEABox.mem_occurringFeats_iff.2 ⟨_, (hsat.create_mem hC).2, by simp⟩

private lemma classObj_inc_classFeat_mem
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsat : IsSaturated A') {C : LEConcept RBox RDia ConceptName}
    (hC : C ∈ A'.occurringConcepts) :
    LEAssertion.pos (.rel (.incRel (.classObj C) (.classFeat C))) ∈ A' :=
  hsat.basicI_mem (hsat.create_mem hC).1 (hsat.create_mem hC).2

/-- Truth lemma for `canonicalModel`: for every concept `C` occurring in a saturated tableau `A'`
containing `embedABox A`, the isolated elements `none` lie outside both the extent and intent of
`C.eval M`, and for every occurring object constant `b` and feature constant `y`, membership in the
extent or intent of `C.eval M` is equivalent to `b I x_C ∈ A'` or `a_C I y ∈ A'`, respectively. -/
theorem canonicalModel_truth
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') (hsat : IsSaturated A')
    (C : LEConcept RBox RDia ConceptName) (hC : C ∈ A'.occurringConcepts) :
    let M := canonicalModel hsub hsat
    none ∉ (C.eval M).extent ∧
    none ∉ (C.eval M).intent ∧
    (∀ (b : TableauObj OBJ RBox RDia ConceptName) (hb : b ∈ A'.occurringObjs),
      some ⟨b, hb⟩ ∈ (C.eval M).extent ↔
        LEAssertion.pos (.rel (.incRel b (.classFeat C))) ∈ A') ∧
    (∀ (y : TableauFeat FEAT RBox RDia ConceptName) (hy : y ∈ A'.occurringFeats),
      some ⟨y, hy⟩ ∈ (C.eval M).intent ↔
        LEAssertion.pos (.rel (.incRel (.classObj C) y)) ∈ A') := by
  induction C with
  | atom D =>
    dsimp only
    refine ⟨?_, ?_, fun b hb ↦ ?_, fun y hy ↦ ?_⟩
    · rw [LEConcept.eval_atom, canonicalConceptVal_extent_of_mem hsat hC]
      simp
    · rw [LEConcept.eval_atom, canonicalConceptVal_intent_of_mem hsat hC]
      simp
    · rw [LEConcept.eval_atom, canonicalConceptVal_extent_of_mem hsat hC]
      simp
    · rw [LEConcept.eval_atom, canonicalConceptVal_intent_of_mem hsat hC]
      simp
  | and C₁ C₂ ih₁ ih₂ =>
    have hC₁ : C₁ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    have hC₂ : C₂ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    obtain ⟨hnoneO₁, _, hobj₁, _⟩ := ih₁ hC₁
    obtain ⟨_, _, hobj₂, _⟩ := ih₂ hC₂
    have hobj : ∀ (b : TableauObj OBJ RBox RDia ConceptName) (hb : b ∈ A'.occurringObjs),
        some ⟨b, hb⟩ ∈ ((C₁.and C₂).eval (canonicalModel hsub hsat)).extent ↔
          LEAssertion.pos (.rel (.incRel b (.classFeat (C₁.and C₂)))) ∈ A' := by
      intro b hb
      rw [LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff, hobj₁ b hb, hobj₂ b hb]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hb₁ : LEAssertion.pos (.objMem b C₁) ∈ A' := hsat.appendFeat_mem h1
        have hb₂ : LEAssertion.pos (.objMem b C₂) ∈ A' := hsat.appendFeat_mem h2
        have hband : LEAssertion.pos (.objMem b (C₁.and C₂)) ∈ A' :=
          hsat.andObjInv_mem hb₁ hb₂ hC
        exact hsat.basicI_mem hband (hsat.create_mem hC).2
      · have hband : LEAssertion.pos (.objMem b (C₁.and C₂)) ∈ A' := hsat.appendFeat_mem h
        obtain ⟨hb₁, hb₂⟩ := hsat.andObj_mem hband
        exact ⟨hsat.basicI_mem hb₁ (hsat.create_mem hC₁).2,
          hsat.basicI_mem hb₂ (hsat.create_mem hC₂).2⟩
    have hnoneO : none ∉ ((C₁.and C₂).eval (canonicalModel hsub hsat)).extent := by
      rw [LEConcept.eval_and, Concept.extent_inf, Set.mem_inter_iff]
      exact fun h ↦ hnoneO₁ h.1
    have haC : some ⟨.classObj (C₁.and C₂), classObj_mem_occurringObjs_of_concept hsat hC⟩ ∈
        ((C₁.and C₂).eval (canonicalModel hsub hsat)).extent :=
      (hobj _ _).2 (classObj_inc_classFeat_mem hsat hC)
    have hnoneF : none ∉ ((C₁.and C₂).eval (canonicalModel hsub hsat)).intent := by
      rw [LEConcept.eval_and, Concept.intent_inf]
      intro h
      exact @h _ haC
    refine ⟨hnoneO, hnoneF, hobj, fun y hy ↦ ?_⟩
    rw [LEConcept.eval_and, Concept.intent_inf]
    refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
    · exact @h _ haC
    · rcases u with _ | ⟨b, hb⟩
      · exact absurd hu hnoneO
      · have hbinc := (hobj b hb).1 hu
        exact hsat.basicI_mem (hsat.appendFeat_mem hbinc) (hsat.appendObj_mem h)
  | or C₁ C₂ ih₁ ih₂ =>
    have hC₁ : C₁ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    have hC₂ : C₂ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    obtain ⟨_, hnoneF₁, _, hfeat₁⟩ := ih₁ hC₁
    obtain ⟨_, _, _, hfeat₂⟩ := ih₂ hC₂
    have hfeat : ∀ (y : TableauFeat FEAT RBox RDia ConceptName) (hy : y ∈ A'.occurringFeats),
        some ⟨y, hy⟩ ∈ ((C₁.or C₂).eval (canonicalModel hsub hsat)).intent ↔
          LEAssertion.pos (.rel (.incRel (.classObj (C₁.or C₂)) y)) ∈ A' := by
      intro y hy
      rw [LEConcept.eval_or, Concept.intent_sup, Set.mem_inter_iff, hfeat₁ y hy, hfeat₂ y hy]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hy₁ : LEAssertion.pos (.featMem y C₁) ∈ A' := hsat.appendObj_mem h1
        have hy₂ : LEAssertion.pos (.featMem y C₂) ∈ A' := hsat.appendObj_mem h2
        have hyor : LEAssertion.pos (.featMem y (C₁.or C₂)) ∈ A' :=
          hsat.orFeatInv_mem hy₁ hy₂ hC
        exact hsat.basicI_mem (hsat.create_mem hC).1 hyor
      · have hyor : LEAssertion.pos (.featMem y (C₁.or C₂)) ∈ A' := hsat.appendObj_mem h
        obtain ⟨hy₁, hy₂⟩ := hsat.orFeat_mem hyor
        exact ⟨hsat.basicI_mem (hsat.create_mem hC₁).1 hy₁,
          hsat.basicI_mem (hsat.create_mem hC₂).1 hy₂⟩
    have hnoneF : none ∉ ((C₁.or C₂).eval (canonicalModel hsub hsat)).intent := by
      rw [LEConcept.eval_or, Concept.intent_sup, Set.mem_inter_iff]
      exact fun h ↦ hnoneF₁ h.1
    have hxC : some ⟨.classFeat (C₁.or C₂), classFeat_mem_occurringFeats_of_concept hsat hC⟩ ∈
        ((C₁.or C₂).eval (canonicalModel hsub hsat)).intent :=
      (hfeat _ _).2 (classObj_inc_classFeat_mem hsat hC)
    have hnoneO : none ∉ ((C₁.or C₂).eval (canonicalModel hsub hsat)).extent := by
      rw [LEConcept.eval_or, Concept.extent_sup]
      intro h
      exact @h _ hxC
    refine ⟨hnoneO, hnoneF, fun b hb ↦ ?_, hfeat⟩
    rw [LEConcept.eval_or, Concept.extent_sup]
    refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
    · exact @h _ hxC
    · rcases u with _ | ⟨y, hy⟩
      · exact absurd hu hnoneF
      · have hyinc := (hfeat y hy).1 hu
        exact hsat.basicI_mem (hsat.appendFeat_mem h) (hsat.appendObj_mem hyinc)
  | box r C₁ ih₁ =>
    have hC₁ : C₁ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    obtain ⟨_, hnoneF₁, _, hfeat₁⟩ := ih₁ hC₁
    have hobj : ∀ (b : TableauObj OBJ RBox RDia ConceptName) (hb : b ∈ A'.occurringObjs),
        some ⟨b, hb⟩ ∈ ((C₁.box r).eval (canonicalModel hsub hsat)).extent ↔
          LEAssertion.pos (.rel (.incRel b (.classFeat (C₁.box r)))) ∈ A' := by
      intro b hb
      rw [LEConcept.eval_box, EnrichedConceptFrame.box_def, Concept.boxOp_extent]
      refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
      · have hxC₁ : some ⟨.classFeat C₁, classFeat_mem_occurringFeats_of_concept hsat hC₁⟩ ∈
            (C₁.eval (canonicalModel hsub hsat)).intent :=
          (hfeat₁ _ _).2 (classObj_inc_classFeat_mem hsat hC₁)
        have hboxRel : LEAssertion.pos (.rel (.boxRel b r (.classFeat C₁))) ∈ A' := @h _ hxC₁
        exact (hsat.adjBox_mem hboxRel).2
      · rcases u with _ | ⟨y, hy⟩
        · exact absurd hu hnoneF₁
        · have hyinc : LEAssertion.pos (.rel (.incRel (.classObj C₁) y)) ∈ A' :=
            (hfeat₁ y hy).1 hu
          have hboxRel₁ : LEAssertion.pos (.rel (.boxRel b r (.classFeat C₁))) ∈ A' :=
            hsat.compatBoxFeat_mem h
          have hdiaInc : LEAssertion.pos
              (.rel (.incRel (b.diaBlack r) (.classFeat C₁))) ∈ A' :=
            (hsat.adjBox_mem hboxRel₁).1
          have hdiaMem : LEAssertion.pos (.objMem (b.diaBlack r) C₁) ∈ A' :=
            hsat.appendFeat_mem hdiaInc
          have hyMem : LEAssertion.pos (.featMem y C₁) ∈ A' :=
            hsat.appendObj_mem hyinc
          have hdiaIncY : LEAssertion.pos (.rel (.incRel (b.diaBlack r) y)) ∈ A' :=
            hsat.basicI_mem hdiaMem hyMem
          exact hsat.compatBoxObj_mem hdiaIncY
    have hnoneO : none ∉ ((C₁.box r).eval (canonicalModel hsub hsat)).extent := by
      rw [LEConcept.eval_box, EnrichedConceptFrame.box_def, Concept.boxOp_extent]
      intro h
      have hxC₁ : some ⟨.classFeat C₁, classFeat_mem_occurringFeats_of_concept hsat hC₁⟩ ∈
          (C₁.eval (canonicalModel hsub hsat)).intent :=
        (hfeat₁ _ _).2 (classObj_inc_classFeat_mem hsat hC₁)
      exact @h _ hxC₁
    have haC : some ⟨.classObj (C₁.box r), classObj_mem_occurringObjs_of_concept hsat hC⟩ ∈
        ((C₁.box r).eval (canonicalModel hsub hsat)).extent :=
      (hobj _ _).2 (classObj_inc_classFeat_mem hsat hC)
    have hnoneF : none ∉ ((C₁.box r).eval (canonicalModel hsub hsat)).intent := by
      rw [LEConcept.eval_box, EnrichedConceptFrame.box_def, Concept.boxOp_intent]
      intro h
      exact @h _ haC
    refine ⟨hnoneO, hnoneF, hobj, fun y hy ↦ ?_⟩
    rw [LEConcept.eval_box, EnrichedConceptFrame.box_def, Concept.boxOp_intent]
    refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
    · exact @h _ haC
    · rcases u with _ | ⟨b, hb⟩
      · exact absurd hu hnoneO
      · have hbinc := (hobj b hb).1 hu
        exact hsat.basicI_mem (hsat.appendFeat_mem hbinc) (hsat.appendObj_mem h)
  | dia r C₁ ih₁ =>
    have hC₁ : C₁ ∈ A'.occurringConcepts :=
      occurringConcepts_subformulas_closed hC (by simp)
    obtain ⟨hnoneO₁, _, hobj₁, _⟩ := ih₁ hC₁
    have hfeat : ∀ (y : TableauFeat FEAT RBox RDia ConceptName) (hy : y ∈ A'.occurringFeats),
        some ⟨y, hy⟩ ∈ ((C₁.dia r).eval (canonicalModel hsub hsat)).intent ↔
          LEAssertion.pos (.rel (.incRel (.classObj (C₁.dia r)) y)) ∈ A' := by
      intro y hy
      rw [LEConcept.eval_dia, EnrichedConceptFrame.dia_def, Concept.diaOp_intent]
      refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
      · have haC₁ : some ⟨.classObj C₁, classObj_mem_occurringObjs_of_concept hsat hC₁⟩ ∈
            (C₁.eval (canonicalModel hsub hsat)).extent :=
          (hobj₁ _ _).2 (classObj_inc_classFeat_mem hsat hC₁)
        have hdiaRel : LEAssertion.pos (.rel (.diaRel y r (.classObj C₁))) ∈ A' := @h _ haC₁
        exact (hsat.adjDia_mem hdiaRel).1
      · rcases u with _ | ⟨b, hb⟩
        · exact absurd hu hnoneO₁
        · have hbinc : LEAssertion.pos (.rel (.incRel b (.classFeat C₁))) ∈ A' :=
            (hobj₁ b hb).1 hu
          have hdiaRel₁ : LEAssertion.pos (.rel (.diaRel y r (.classObj C₁))) ∈ A' :=
            hsat.compatDiaObj_mem h
          have hboxInc : LEAssertion.pos
              (.rel (.incRel (.classObj C₁) (y.boxBlack r))) ∈ A' :=
            (hsat.adjDia_mem hdiaRel₁).2
          have hboxMem : LEAssertion.pos (.featMem (y.boxBlack r) C₁) ∈ A' :=
            hsat.appendObj_mem hboxInc
          have hbMem : LEAssertion.pos (.objMem b C₁) ∈ A' :=
            hsat.appendFeat_mem hbinc
          have hboxIncB : LEAssertion.pos (.rel (.incRel b (y.boxBlack r))) ∈ A' :=
            hsat.basicI_mem hbMem hboxMem
          exact hsat.compatDiaFeat_mem hboxIncB
    have hnoneF : none ∉ ((C₁.dia r).eval (canonicalModel hsub hsat)).intent := by
      rw [LEConcept.eval_dia, EnrichedConceptFrame.dia_def, Concept.diaOp_intent]
      intro h
      have haC₁ : some ⟨.classObj C₁, classObj_mem_occurringObjs_of_concept hsat hC₁⟩ ∈
          (C₁.eval (canonicalModel hsub hsat)).extent :=
        (hobj₁ _ _).2 (classObj_inc_classFeat_mem hsat hC₁)
      exact @h _ haC₁
    have hxC : some ⟨.classFeat (C₁.dia r), classFeat_mem_occurringFeats_of_concept hsat hC⟩ ∈
        ((C₁.dia r).eval (canonicalModel hsub hsat)).intent :=
      (hfeat _ _).2 (classObj_inc_classFeat_mem hsat hC)
    have hnoneO : none ∉ ((C₁.dia r).eval (canonicalModel hsub hsat)).extent := by
      rw [LEConcept.eval_dia, EnrichedConceptFrame.dia_def, Concept.diaOp_extent]
      intro h
      exact @h _ hxC
    refine ⟨hnoneO, hnoneF, fun b hb ↦ ?_, hfeat⟩
    rw [LEConcept.eval_dia, EnrichedConceptFrame.dia_def, Concept.diaOp_extent]
    refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
    · exact @h _ hxC
    · rcases u with _ | ⟨y, hy⟩
      · exact absurd hu hnoneF
      · have hyinc := (hfeat y hy).1 hu
        exact hsat.basicI_mem (hsat.appendFeat_mem h) (hsat.appendObj_mem hyinc)

/-- Soundness of complete tableaux: for any $\mathrm{LE}$-$\mathcal{ALC}$ ABox `A` and any complete
(saturated and clash-free) tableau `A'` containing `embedABox A`, the canonical model
`canonicalModel hsub hcomp.1` satisfies `A`. -/
theorem canonicalModel_satisfiesABox
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hsub : embedABox A ⊆ A') (hcomp : IsCompleteTableau A') :
    (canonicalModel hsub hcomp.1).SatisfiesABox A := by
  obtain ⟨hsat, hnclash⟩ := hcomp
  intro φ hφ
  have hemb : embedAssertion φ ∈ A' := hsub (mem_embedABox_iff.2 ⟨φ, hφ, rfl⟩)
  rcases φ with (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩) | (⟨β⟩ | ⟨a, C⟩ | ⟨x, C⟩)
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_pos,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_boxRel,
        dite_eq_left ha, dite_eq_left hx, canonicalRBox_some_some]
      exact hemb
    · have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_pos,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_diaRel,
        dite_eq_left ha, dite_eq_left hx, canonicalRDia_some_some]
      exact hemb
    · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_pos,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_incRel,
        dite_eq_left ha, dite_eq_left hx, canonicalI_some_some]
      exact hemb
  · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
    have hC : C ∈ A'.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inl ⟨.orig a, hemb⟩⟩
    have hinc : LEAssertion.pos (.rel (.incRel (.orig a) (.classFeat C))) ∈ A' :=
      hsat.basicI_mem hemb (hsat.create_mem hC).2
    simp only [LEInterpretation.satisfiesAssertion_pos,
      LEInterpretation.satisfiesPosAssertion_objMem, dite_eq_left ha]
    exact ((canonicalModel_truth hsub hsat C hC).2.2.1 _ _).2 hinc
  · have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
    have hC : C ∈ A'.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inr (.inl ⟨.orig x, hemb⟩)⟩
    have hinc : LEAssertion.pos (.rel (.incRel (.classObj C) (.orig x))) ∈ A' :=
      hsat.basicI_mem (hsat.create_mem hC).1 hemb
    simp only [LEInterpretation.satisfiesAssertion_pos,
      LEInterpretation.satisfiesPosAssertion_featMem, dite_eq_left hx]
    exact ((canonicalModel_truth hsub hsat C hC).2.2.2 _ _).2 hinc
  · rcases β with ⟨a, r, x⟩ | ⟨x, r, a⟩ | ⟨a, x⟩
    · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_neg,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_boxRel,
        dite_eq_left ha, dite_eq_left hx, canonicalRBox_some_some]
      intro hpos
      exact hnclash ⟨.boxRel (.orig a) r (.orig x), hpos, hemb⟩
    · have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_neg,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_diaRel,
        dite_eq_left ha, dite_eq_left hx, canonicalRDia_some_some]
      intro hpos
      exact hnclash ⟨.diaRel (.orig x) r (.orig a), hpos, hemb⟩
    · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
      have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
      simp only [LEInterpretation.satisfiesAssertion_neg,
        LEInterpretation.satisfiesPosAssertion_rel, LEInterpretation.satisfiesRelTerm_incRel,
        dite_eq_left ha, dite_eq_left hx, canonicalI_some_some]
      intro hpos
      exact hnclash ⟨.incRel (.orig a) (.orig x), hpos, hemb⟩
  · have ha : a ∈ A.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hφ, by simp⟩
    have hC : C ∈ A'.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2
        ⟨C, C.self_mem_subformulas, .inr (.inr (.inl ⟨.orig a, hemb⟩))⟩
    have hninc : LEAssertion.neg (.rel (.incRel (.orig a) (.classFeat C))) ∈ A' :=
      hsat.negObj_mem hemb
    simp only [LEInterpretation.satisfiesAssertion_neg,
      LEInterpretation.satisfiesPosAssertion_objMem, dite_eq_left ha]
    intro hmem
    have hinc := ((canonicalModel_truth hsub hsat C hC).2.2.1 (.orig a)
      (orig_mem_occurringObjs_of_embed_subset hsub ha)).1 hmem
    exact hnclash ⟨.incRel (.orig a) (.classFeat C), hinc, hninc⟩
  · have hx : x ∈ A.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hφ, by simp⟩
    have hC : C ∈ A'.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2
        ⟨C, C.self_mem_subformulas, .inr (.inr (.inr ⟨.orig x, hemb⟩))⟩
    have hninc : LEAssertion.neg (.rel (.incRel (.classObj C) (.orig x))) ∈ A' :=
      hsat.negFeat_mem hemb
    simp only [LEInterpretation.satisfiesAssertion_neg,
      LEInterpretation.satisfiesPosAssertion_featMem, dite_eq_left hx]
    intro hmem
    have hinc := ((canonicalModel_truth hsub hsat C hC).2.2.2 (.orig x)
      (orig_mem_occurringFeats_of_embed_subset hsub hx)).1 hmem
    exact hnclash ⟨.incRel (.classObj C) (.orig x), hinc, hninc⟩

/-- Finite model existence from a complete tableau expansion: if `embedABox A` admits a complete
tableau expansion `A'`, then `A` admits a finite model whose object and feature domains have
cardinality at most `(objUniverse A).card + 1` and `(featUniverse A).card + 1`. -/
theorem finiteModelProperty_of_complete
    {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) A') (hcomp : IsCompleteTableau A') :
    ∃ (Obj : Type (max u₁ u₃ u₄ u₅)) (Feat : Type (max u₂ u₃ u₄ u₅))
      (instObj : Fintype Obj) (instFeat : Fintype Feat)
      (M : LEInterpretation OBJ FEAT RBox RDia ConceptName),
      M.Obj = Obj ∧ M.Feat = Feat ∧ M.SatisfiesABox A ∧
      @Fintype.card Obj instObj ≤ (objUniverse A).card + 1 ∧
      @Fintype.card Feat instFeat ≤ (featUniverse A).card + 1 := by
  let M := canonicalModel hexp.subset hcomp.1
  have hobj_le : Fintype.card (CanonicalObj A') ≤ (objUniverse A).card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    exact Nat.add_le_add_right
      (Finset.card_le_card (occurringObjs_subset_objUniverse_of_expansion hexp)) 1
  have hfeat_le : Fintype.card (CanonicalFeat A') ≤ (featUniverse A).card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    exact Nat.add_le_add_right
      (Finset.card_le_card (occurringFeats_subset_featUniverse_of_expansion hexp)) 1
  exact ⟨CanonicalObj A', CanonicalFeat A', inferInstance, inferInstance, M, rfl, rfl,
    canonicalModel_satisfiesABox hexp.subset hcomp, hobj_le, hfeat_le⟩

end TruthLemmaAndSoundness

end

end Papers.arxiv_2307_09561
