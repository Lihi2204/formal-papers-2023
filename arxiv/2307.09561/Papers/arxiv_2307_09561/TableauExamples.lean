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

public import Papers.arxiv_2307_09561.TableauRules
import Mathlib.Tactic.Tauto

/-!
# Derivable Tableau Rules and Worked Examples

Proves the four derivable tableau rules ($\vee_A$, $\wedge_X$, $\mathrm{adj}_\Box$,
$\mathrm{adj}_\Diamond$) in saturated tableaux and verifies two concrete benchmark ABoxes over two
atomic concepts: an inconsistent nested-necessity conjunction ABox (`example1ABox`) that reaches a
clash in finitely many steps, and a consistent non-constructive disjunction ABox (`example2ABox`)
whose explicit 25-assertion saturated completion (`example2Completion`) is clash-free.

## Main declarations

- `tableau_derivable_orObj`, `tableau_derivable_andFeat`, `tableau_derivable_adjBox`,
  `tableau_derivable_adjDia`: the four derivable tableau rules.
- `ExConcept`, `example1ABox`, `example1_reaches_clash`, `example2ABox`,
  `example2Completion`, `example2Completion_expansion_and_complete`, `example2_reaches_complete`:
  concrete clashing and complete-tableau benchmark ABoxes.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v1`), Section 4: derivable
  rules $\vee_A$, $\wedge_X$, $\mathrm{adj}_\Box$, $\mathrm{adj}_\Diamond$ (lines 550–600),
  Example 1 (`example1ABox`, `example1_reaches_clash`, lines 608–642), and Example 2
  (`example2ABox`, `example2Completion`, `example2_reaches_complete`, lines 644–666).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09561

section DerivableRules

variable {OBJ FEAT RBox RDia ConceptName : Type*}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]
  {A : TableauABox OBJ FEAT RBox RDia ConceptName}

/-- Derivable rule `∨_A`: from `b : C₁ ∨ C₂`, `y :: C₁`, and `y :: C₂`, `b I y` is derivable
in a saturated expansion. -/
theorem tableau_derivable_orObj (hsat : IsSaturated A)
    {b : TableauObj OBJ RBox RDia ConceptName} {y : TableauFeat FEAT RBox RDia ConceptName}
    {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (hb : LEAssertion.pos (.objMem b (.or C₁ C₂)) ∈ A)
    (hy₁ : LEAssertion.pos (.featMem y C₁) ∈ A)
    (hy₂ : LEAssertion.pos (.featMem y C₂) ∈ A) :
    LEAssertion.pos (.rel (.incRel b y)) ∈ A := by
  have hocc : C₁.or C₂ ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨C₁.or C₂, (C₁.or C₂).self_mem_subformulas, .inl ⟨b, hb⟩⟩
  exact hsat.basicI_mem hb (hsat.orFeatInv_mem hy₁ hy₂ hocc)

/-- Derivable rule `∧_X`: from `y :: C₁ ∧ C₂`, `b : C₁`, and `b : C₂`, `b I y` is derivable
in a saturated expansion. -/
theorem tableau_derivable_andFeat (hsat : IsSaturated A)
    {y : TableauFeat FEAT RBox RDia ConceptName} {b : TableauObj OBJ RBox RDia ConceptName}
    {C₁ C₂ : LEConcept RBox RDia ConceptName}
    (hy : LEAssertion.pos (.featMem y (.and C₁ C₂)) ∈ A)
    (hb₁ : LEAssertion.pos (.objMem b C₁) ∈ A)
    (hb₂ : LEAssertion.pos (.objMem b C₂) ∈ A) :
    LEAssertion.pos (.rel (.incRel b y)) ∈ A := by
  have hocc : C₁.and C₂ ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2
      ⟨C₁.and C₂, (C₁.and C₂).self_mem_subformulas, .inr (.inl ⟨y, hy⟩)⟩
  exact hsat.basicI_mem (hsat.andObjInv_mem hb₁ hb₂ hocc) hy

/-- Derivable rule `adj_□`: from `♦_r b : C`, `b : [r] C` is derivable in a saturated expansion.
-/
theorem tableau_derivable_adjBox (hsat : IsSaturated A)
    {r : RBox} {b : TableauObj OBJ RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.pos (.objMem (b.diaBlack r) C) ∈ A) :
    LEAssertion.pos (.objMem b (.box r C)) ∈ A := by
  have hC : C ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inl ⟨b.diaBlack r, h⟩⟩
  have hxC : LEAssertion.pos (.featMem (.classFeat C) C) ∈ A := (hsat.create_mem hC).2
  have hinc₁ : LEAssertion.pos (.rel (.incRel (b.diaBlack r) (.classFeat C))) ∈ A :=
    hsat.basicI_mem h hxC
  have hbox : LEAssertion.pos (.rel (.boxRel b r (.classFeat C))) ∈ A :=
    hsat.compatBoxObj_mem hinc₁
  have hinc₂ : LEAssertion.pos (.rel (.incRel b ((TableauFeat.classFeat C).box r))) ∈ A :=
    (hsat.adjBox_mem hbox).2
  rw [TableauFeat.box_classFeat] at hinc₂
  exact hsat.appendFeat_mem hinc₂

/-- Derivable rule `adj_◇`: from `■_r y :: C`, `y :: ⟨r⟩ C` is derivable in a saturated expansion.
-/
theorem tableau_derivable_adjDia (hsat : IsSaturated A)
    {r : RDia} {y : TableauFeat FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName}
    (h : LEAssertion.pos (.featMem (y.boxBlack r) C) ∈ A) :
    LEAssertion.pos (.featMem y (.dia r C)) ∈ A := by
  have hC : C ∈ A.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨C, C.self_mem_subformulas, .inr (.inl ⟨y.boxBlack r, h⟩)⟩
  have haC : LEAssertion.pos (.objMem (.classObj C) C) ∈ A := (hsat.create_mem hC).1
  have hinc₁ : LEAssertion.pos (.rel (.incRel (.classObj C) (y.boxBlack r))) ∈ A :=
    hsat.basicI_mem haC h
  have hdia : LEAssertion.pos (.rel (.diaRel y r (.classObj C))) ∈ A :=
    hsat.compatDiaFeat_mem hinc₁
  have hinc₂ : LEAssertion.pos (.rel (.incRel ((TableauObj.classObj C).dia r) y)) ∈ A :=
    (hsat.adjDia_mem hdia).1
  rw [TableauObj.dia_classObj] at hinc₂
  exact hsat.appendObj_mem hinc₂

end DerivableRules

section Examples

/-- Two-element atomic concept alphabet `{c₁, c₂}` for concrete benchmark ABoxes. -/
inductive ExConcept | c₁ | c₂ deriving DecidableEq, Repr

/-- Boxed atomic concept `[R_□] C₁` over `ExConcept`. -/
abbrev ex1BoxC₁ : LEConcept Unit Unit ExConcept := .box () (.atom .c₁)
/-- Boxed atomic concept `[R_□] C₂` over `ExConcept`. -/
abbrev ex1BoxC₂ : LEConcept Unit Unit ExConcept := .box () (.atom .c₂)
/-- Binary conjunction `C₁ ∧ C₂` over `ExConcept`. -/
abbrev ex1C₁AndC₂ : LEConcept Unit Unit ExConcept :=
  (LEConcept.atom .c₁).and (.atom .c₂)
/-- Boxed conjunction `[R_□](C₁ ∧ C₂)` over `ExConcept`. -/
abbrev ex1BoxConj : LEConcept Unit Unit ExConcept := .box () ex1C₁AndC₂

/-- Concrete ABox `{b : [R_□][R_□] C₁, b : [R_□][R_□] C₂, y :: [R_□](C₁ ∧ C₂), ¬(b R_□ y)}`
testing nested-necessity conjunction distribution. -/
def example1ABox : LEABox Unit Unit Unit Unit ExConcept :=
  { .pos (.objMem () (.box () ex1BoxC₁)),
    .pos (.objMem () (.box () ex1BoxC₂)),
    .pos (.featMem () ex1BoxConj),
    .neg (.rel (.boxRel () () ())) }

private lemma ex1_adjBox_step {A : TableauABox Unit Unit Unit Unit ExConcept}
    (hexp : TableauExpansion (embedABox example1ABox) A)
    {b : TableauObj Unit Unit Unit ExConcept} {C : LEConcept Unit Unit ExConcept}
    (hocc : C ∈ A.occurringConcepts)
    (hb : LEAssertion.pos (.objMem b (.box () C)) ∈ A) :
    ∃ A', TableauExpansion (embedABox example1ABox) A' ∧ A ⊆ A' ∧
      LEAssertion.pos (.objMem (b.diaBlack ()) C) ∈ A' := by
  let A₁ := A ∪ {.pos (.objMem (.classObj C) C), .pos (.featMem (.classFeat C) C)}
  have h1 : TableauExpansion (embedABox example1ABox) A₁ :=
    hexp.tail ⟨_, .create C hocc, rfl⟩
  have hxC : LEAssertion.pos (.featMem (.classFeat C) C) ∈ A₁ := by simp [A₁]
  have hb₁ : LEAssertion.pos (.objMem b (.box () C)) ∈ A₁ := Finset.mem_union_left _ hb
  let A₂ := A₁ ∪ {.pos (.rel (.boxRel b () (.classFeat C)))}
  have h2 : TableauExpansion (embedABox example1ABox) A₂ :=
    h1.tail ⟨_, .boxRule b () C (.classFeat C) hb₁ hxC, rfl⟩
  have hbox : LEAssertion.pos (.rel (.boxRel b () (.classFeat C))) ∈ A₂ := by simp [A₂]
  let A₃ := A₂ ∪ {.pos (.rel (.incRel (b.diaBlack ()) (.classFeat C))),
    .pos (.rel (.incRel b ((TableauFeat.classFeat C).box ())))}
  have h3 : TableauExpansion (embedABox example1ABox) A₃ :=
    h2.tail ⟨_, .adjBox b () (.classFeat C) hbox, rfl⟩
  have hinc : LEAssertion.pos (.rel (.incRel (b.diaBlack ()) (.classFeat C))) ∈ A₃ := by simp [A₃]
  have hsub : A ⊆ A₃ ∪ {.pos (.objMem (b.diaBlack ()) C)} :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  exact ⟨A₃ ∪ {.pos (.objMem (b.diaBlack ()) C)},
    h3.tail ⟨_, .appendFeat (b.diaBlack ()) C hinc, rfl⟩, hsub, by simp⟩

/-- `example1ABox` reaches a clash in finitely many tableau expansion steps. -/
theorem example1_reaches_clash :
    ∃ A', TableauExpansion (embedABox example1ABox) A' ∧ HasClash A' := by
  let A₀ := embedABox example1ABox
  have hneg : LEAssertion.neg (.rel (.boxRel (.orig ()) () (.orig ()))) ∈ A₀ :=
    mem_embedABox_iff.2 ⟨.neg (.rel (.boxRel () () ())), by simp [example1ABox], rfl⟩
  have hb1_0 : LEAssertion.pos (.objMem (.orig ()) (.box () ex1BoxC₁)) ∈ A₀ :=
    mem_embedABox_iff.2 ⟨.pos (.objMem () (.box () ex1BoxC₁)), by simp [example1ABox], rfl⟩
  have hb2_0 : LEAssertion.pos (.objMem (.orig ()) (.box () ex1BoxC₂)) ∈ A₀ :=
    mem_embedABox_iff.2 ⟨.pos (.objMem () (.box () ex1BoxC₂)), by simp [example1ABox], rfl⟩
  have hy_0 : LEAssertion.pos (.featMem (.orig ()) ex1BoxConj) ∈ A₀ :=
    mem_embedABox_iff.2 ⟨.pos (.featMem () ex1BoxConj), by simp [example1ABox], rfl⟩
  have hocc_boxC1 : ex1BoxC₁ ∈ A₀.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨.box () ex1BoxC₁, by simp, .inl ⟨.orig (), hb1_0⟩⟩
  obtain ⟨A₁, hE1, _, hdb1⟩ := ex1_adjBox_step Relation.ReflTransGen.refl hocc_boxC1 hb1_0
  have hocc_c1 : LEConcept.atom .c₁ ∈ A₁.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2
      ⟨ex1BoxC₁, by simp [ex1BoxC₁], .inl ⟨(TableauObj.orig ()).diaBlack (), hdb1⟩⟩
  obtain ⟨A₂, hE2, _, hddb1⟩ := ex1_adjBox_step hE1 hocc_c1 hdb1
  have hocc_boxC2 : ex1BoxC₂ ∈ A₂.occurringConcepts :=
    LEABox.occurringConcepts_mono hE2.subset
      (LEABox.mem_occurringConcepts_iff.2 ⟨.box () ex1BoxC₂, by simp, .inl ⟨.orig (), hb2_0⟩⟩)
  obtain ⟨A₃, hE3, h23, hdb2⟩ := ex1_adjBox_step hE2 hocc_boxC2 (hE2.subset hb2_0)
  have hocc_c2 : LEConcept.atom .c₂ ∈ A₃.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2
      ⟨ex1BoxC₂, by simp [ex1BoxC₂], .inl ⟨(TableauObj.orig ()).diaBlack (), hdb2⟩⟩
  obtain ⟨A₄, hE4, h34, hddb2⟩ := ex1_adjBox_step hE3 hocc_c2 hdb2
  have hddb1_4 : LEAssertion.pos (.objMem (((TableauObj.orig ()).diaBlack ()).diaBlack ())
      (.atom .c₁)) ∈ A₄ := h34 (h23 hddb1)
  have hy_4 : LEAssertion.pos (.featMem (.orig ()) ex1BoxConj) ∈ A₄ := hE4.subset hy_0
  have hocc_conj : ex1C₁AndC₂ ∈ A₄.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2
      ⟨ex1BoxConj, by simp [ex1BoxConj], .inr (.inl ⟨.orig (), hy_4⟩)⟩
  let A₅ := A₄ ∪ {.pos (.objMem (.classObj ex1C₁AndC₂) ex1C₁AndC₂),
    .pos (.featMem (.classFeat ex1C₁AndC₂) ex1C₁AndC₂)}
  have hE5 : TableauExpansion A₀ A₅ := hE4.tail ⟨_, .create ex1C₁AndC₂ hocc_conj, rfl⟩
  let b₂ : TableauObj Unit Unit Unit ExConcept :=
    ((TableauObj.orig ()).diaBlack ()).diaBlack ()
  have hocc_conj5 : ex1C₁AndC₂ ∈ A₅.occurringConcepts :=
    LEABox.occurringConcepts_mono Finset.subset_union_left hocc_conj
  let A₆ := A₅ ∪ {.pos (.objMem b₂ ex1C₁AndC₂)}
  have hE6 : TableauExpansion A₀ A₆ := hE5.tail ⟨_, .andObjInv b₂ (.atom .c₁) (.atom .c₂)
    (Finset.mem_union_left _ hddb1_4) (Finset.mem_union_left _ hddb2) hocc_conj5, rfl⟩
  let A₇ := A₆ ∪ {.pos (.rel (.incRel b₂ (.classFeat ex1C₁AndC₂)))}
  have hE7 : TableauExpansion A₀ A₇ := hE6.tail ⟨_, .basicI b₂ (.classFeat ex1C₁AndC₂)
    ex1C₁AndC₂ (by simp [A₆]) (by simp [A₅, A₆]), rfl⟩
  let b₁ : TableauObj Unit Unit Unit ExConcept := (TableauObj.orig ()).diaBlack ()
  let A₈ := A₇ ∪ {.pos (.rel (.boxRel b₁ () (.classFeat ex1C₁AndC₂)))}
  have hE8 : TableauExpansion A₀ A₈ :=
    hE7.tail ⟨_, .compatBoxObj () b₁ (.classFeat ex1C₁AndC₂) (by simp [A₇, b₂, b₁]), rfl⟩
  let A₉ := A₈ ∪ {.pos (.rel (.incRel (b₁.diaBlack ()) (.classFeat ex1C₁AndC₂))),
    .pos (.rel (.incRel b₁ ((TableauFeat.classFeat ex1C₁AndC₂).box ())))}
  have hE9 : TableauExpansion A₀ A₉ :=
    hE8.tail ⟨_, .adjBox b₁ () (.classFeat ex1C₁AndC₂) (Finset.mem_union_right _ (by simp)), rfl⟩
  have hinc9 : LEAssertion.pos (.rel (.incRel b₁ (.classFeat ex1BoxConj))) ∈ A₉ :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl))
  let A₁₀ := A₉ ∪ {.pos (.objMem b₁ ex1BoxConj)}
  have hE10 : TableauExpansion A₀ A₁₀ :=
    hE9.tail ⟨_, .appendFeat b₁ ex1BoxConj hinc9, rfl⟩
  let A₁₁ := A₁₀ ∪ {.pos (.rel (.boxRel (.orig ()) () (.classFeat ex1BoxConj)))}
  have hE11 : TableauExpansion A₀ A₁₁ :=
    hE10.tail ⟨_, .compatBoxObj () (.orig ()) (.classFeat ex1BoxConj)
      (Finset.mem_union_left _ hinc9), rfl⟩
  let A₁₂ := A₁₁ ∪ {.pos (.rel (.incRel ((TableauObj.orig ()).diaBlack ())
      (.classFeat ex1BoxConj))),
    .pos (.rel (.incRel (.orig ()) ((TableauFeat.classFeat ex1BoxConj).box ())))}
  have hE12 : TableauExpansion A₀ A₁₂ :=
    hE11.tail ⟨_, .adjBox (.orig ()) () (.classFeat ex1BoxConj)
      (Finset.mem_union_right _ (by simp)), rfl⟩
  have hinc12 : LEAssertion.pos (.rel (.incRel (.orig ())
      (.classFeat (.box () ex1BoxConj)))) ∈ A₁₂ :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl))
  let A₁₃ := A₁₂ ∪ {.pos (.objMem (.orig ()) (.box () ex1BoxConj))}
  have hE13 : TableauExpansion A₀ A₁₃ :=
    hE12.tail ⟨_, .appendFeat (.orig ()) (.box () ex1BoxConj) hinc12, rfl⟩
  let A₁₄ := A₁₃ ∪ {.pos (.rel (.boxRel (.orig ()) () (.orig ())))}
  have hE14 : TableauExpansion A₀ A₁₄ :=
    hE13.tail ⟨_, .boxRule (.orig ()) () ex1BoxConj (.orig ())
      (Finset.mem_union_right _ (by simp)) (hE13.subset hy_0), rfl⟩
  exact ⟨A₁₄, hE14, .boxRel (.orig ()) () (.orig ()),
    Finset.mem_union_right _ (by simp), hE14.subset hneg⟩

/-- Concrete ABox `{¬(b I y), y :: C₁, ¬(b : C₂), b : C₁ ∨ C₂, b R_□ y}` witnessing consistent
non-constructive disjunction. -/
def example2ABox : LEABox Unit Unit Unit Unit ExConcept :=
  { .neg (.rel (.incRel () ())),
    .pos (.featMem () (.atom .c₁)),
    .neg (.objMem () (.atom .c₂)),
    .pos (.objMem () ((LEConcept.atom .c₁).or (.atom .c₂))),
    .pos (.rel (.boxRel () () ())) }

/-- Atomic concept `C₁` over `ExConcept`. -/
abbrev ex2C₁ : LEConcept Unit Unit ExConcept := .atom .c₁
/-- Atomic concept `C₂` over `ExConcept`. -/
abbrev ex2C₂ : LEConcept Unit Unit ExConcept := .atom .c₂
/-- Binary disjunction `C₁ ∨ C₂` over `ExConcept`. -/
abbrev ex2Disj : LEConcept Unit Unit ExConcept := ex2C₁.or ex2C₂

/-- Explicit 25-assertion saturated tableau completion of `embedABox example2ABox`. -/
def example2Completion : TableauABox Unit Unit Unit Unit ExConcept :=
  { .neg (.rel (.incRel (.orig ()) (.orig ()))),
    .pos (.featMem (.orig ()) ex2C₁),
    .neg (.objMem (.orig ()) ex2C₂),
    .pos (.objMem (.orig ()) ex2Disj),
    .pos (.rel (.boxRel (.orig ()) () (.orig ()))),
    .pos (.objMem (.classObj ex2C₁) ex2C₁),
    .pos (.featMem (.classFeat ex2C₁) ex2C₁),
    .pos (.objMem (.classObj ex2C₂) ex2C₂),
    .pos (.featMem (.classFeat ex2C₂) ex2C₂),
    .pos (.objMem (.classObj ex2Disj) ex2Disj),
    .pos (.featMem (.classFeat ex2Disj) ex2Disj),
    .pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2C₁))),
    .pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2C₂))),
    .pos (.rel (.incRel (.classObj ex2Disj) (.classFeat ex2Disj))),
    .pos (.objMem (.classObj ex2C₁) ex2Disj),
    .pos (.objMem (.classObj ex2C₂) ex2Disj),
    .pos (.featMem (.classFeat ex2Disj) ex2C₁),
    .pos (.featMem (.classFeat ex2Disj) ex2C₂),
    .pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2Disj))),
    .pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2Disj))),
    .pos (.rel (.incRel (.orig ()) (.classFeat ex2Disj))),
    .pos (.rel (.incRel (.classObj ex2C₁) (.orig ()))),
    .pos (.rel (.incRel ((TableauObj.orig ()).diaBlack ()) (.orig ()))),
    .pos (.rel (.incRel (.orig ()) ((TableauFeat.orig ()).box ()))),
    .neg (.rel (.incRel (.orig ()) (.classFeat ex2C₂))) }

/-- `y :: C₁` belongs to `example2ABox`. -/
theorem example2ABox_featMem_c₁ :
    LEAssertion.pos (.featMem () (.atom .c₁)) ∈ example2ABox := by
  simp [example2ABox]

/-- The concepts occurring in `example2Completion` are `{C₁, C₂, C₁ ∨ C₂}`. -/
theorem example2Completion_occurringConcepts :
    example2Completion.occurringConcepts = {ex2C₁, ex2C₂, ex2Disj} := by
  ext C
  simp only [LEABox.mem_occurringConcepts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨C₀, hC₀, hmem⟩
    have hcases : C₀ = ex2C₁ ∨ C₀ = ex2C₂ ∨ C₀ = ex2Disj := by
      rcases hmem with ⟨b, hm⟩ | ⟨y, hm⟩ | ⟨b, hm⟩ | ⟨y, hm⟩ <;>
        simp [example2Completion, ex2C₁, ex2C₂, ex2Disj] at hm <;> tauto
    rcases hcases with rfl | rfl | rfl
    · simp only [ex2C₁, LEConcept.mem_subformulas_atom] at hC₀; exact .inl hC₀
    · simp only [ex2C₂, LEConcept.mem_subformulas_atom] at hC₀; exact .inr (.inl hC₀)
    · simp only [ex2Disj, ex2C₁, ex2C₂, LEConcept.mem_subformulas_or,
        LEConcept.mem_subformulas_atom] at hC₀
      exact hC₀.elim (fun h ↦ .inr (.inr h))
        (fun h ↦ h.elim (fun h ↦ .inl h) (fun h ↦ .inr (.inl h)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨ex2C₁, by simp, .inr (.inl ⟨.orig (), by simp [example2Completion]⟩)⟩
    · exact ⟨ex2C₂, by simp, .inr (.inr (.inl ⟨.orig (), by simp [example2Completion]⟩))⟩
    · exact ⟨ex2Disj, by simp, .inl ⟨.orig (), by simp [example2Completion]⟩⟩

/-- `a_C I y ∈ example2Completion` iff `C = C₁`. -/
theorem classObj_incRel_orig_mem_example2Completion_iff (C : LEConcept Unit Unit ExConcept) :
    LEAssertion.pos (.rel (.incRel (.classObj C) (.orig ()))) ∈ example2Completion ↔
      C = .atom .c₁ := by
  simp [example2Completion, ex2C₁, ex2C₂, ex2Disj]

private lemma ex2_mem_objMem {b : TableauObj Unit Unit Unit ExConcept}
    {C : LEConcept Unit Unit ExConcept}
    (h : LEAssertion.pos (.objMem b C) ∈ example2Completion) :
    (b = .classObj ex2C₁ ∧ C = ex2C₁) ∨ (b = .classObj ex2C₂ ∧ C = ex2C₂) ∨
    (b = .classObj ex2Disj ∧ C = ex2Disj) ∨ (b = .classObj ex2C₁ ∧ C = ex2Disj) ∨
    (b = .classObj ex2C₂ ∧ C = ex2Disj) ∨ (b = .orig () ∧ C = ex2Disj) := by
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
    LEPosAssertion.objMem.injEq, reduceCtorEq, false_or, or_false] at h
  tauto

private lemma ex2_mem_featMem {y : TableauFeat Unit Unit Unit ExConcept}
    {C : LEConcept Unit Unit ExConcept}
    (h : LEAssertion.pos (.featMem y C) ∈ example2Completion) :
    (y = .classFeat ex2C₁ ∧ C = ex2C₁) ∨ (y = .classFeat ex2C₂ ∧ C = ex2C₂) ∨
    (y = .classFeat ex2Disj ∧ C = ex2Disj) ∨ (y = .classFeat ex2Disj ∧ C = ex2C₁) ∨
    (y = .classFeat ex2Disj ∧ C = ex2C₂) ∨ (y = .orig () ∧ C = ex2C₁) := by
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
    LEPosAssertion.featMem.injEq, reduceCtorEq, false_or, or_false] at h
  tauto

private lemma ex2_mem_incRel {b : TableauObj Unit Unit Unit ExConcept}
    {y : TableauFeat Unit Unit Unit ExConcept}
    (h : LEAssertion.pos (.rel (.incRel b y)) ∈ example2Completion) :
    (b = .classObj ex2C₁ ∧ y = .classFeat ex2C₁) ∨
    (b = .classObj ex2C₂ ∧ y = .classFeat ex2C₂) ∨
    (b = .classObj ex2Disj ∧ y = .classFeat ex2Disj) ∨
    (b = .classObj ex2C₁ ∧ y = .classFeat ex2Disj) ∨
    (b = .classObj ex2C₂ ∧ y = .classFeat ex2Disj) ∨
    (b = .orig () ∧ y = .classFeat ex2Disj) ∨
    (b = .classObj ex2C₁ ∧ y = .orig ()) ∨
    (b = (TableauObj.orig ()).diaBlack () ∧ y = .orig ()) ∨
    (b = .orig () ∧ y = (TableauFeat.orig ()).box ()) := by
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
    LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq, reduceCtorEq, false_or, or_false] at h
  tauto

private lemma ex2_mem_boxRel {b : TableauObj Unit Unit Unit ExConcept} {r : Unit}
    {y : TableauFeat Unit Unit Unit ExConcept}
    (h : LEAssertion.pos (.rel (.boxRel b r y)) ∈ example2Completion) :
    b = .orig () ∧ y = .orig () := by
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
    LEPosAssertion.rel.injEq, LERelTerm.boxRel.injEq, reduceCtorEq, false_or, or_false] at h
  exact ⟨h.1, h.2.2⟩

private lemma ex2_not_mem_diaRel {y : TableauFeat Unit Unit Unit ExConcept} {r : Unit}
    {b : TableauObj Unit Unit Unit ExConcept}
    (h : LEAssertion.pos (.rel (.diaRel y r b)) ∈ example2Completion) : False := by
  simp [example2Completion] at h

private lemma ex2_mem_negObj {b : TableauObj Unit Unit Unit ExConcept}
    {C : LEConcept Unit Unit ExConcept}
    (h : LEAssertion.neg (.objMem b C) ∈ example2Completion) :
    b = .orig () ∧ C = ex2C₂ := by
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.neg.injEq,
    LEPosAssertion.objMem.injEq, reduceCtorEq, false_or, or_false] at h
  exact h

private lemma ex2_not_mem_negFeat {y : TableauFeat Unit Unit Unit ExConcept}
    {C : LEConcept Unit Unit ExConcept}
    (h : LEAssertion.neg (.featMem y C) ∈ example2Completion) : False := by
  simp [example2Completion] at h

private lemma ex2_saturated : IsSaturated example2Completion := by
  intro added hrule
  cases hrule with
  | create C hC =>
    rw [example2Completion_occurringConcepts] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp [Finset.insert_subset_iff, example2Completion]
  | basicI b y C hb hy =>
    rcases ex2_mem_objMem hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ex2_mem_featMem hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
          ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      cases h <;> simp [Finset.singleton_subset_iff, example2Completion]
  | andObj b C₁ C₂ h =>
    rcases ex2_mem_objMem h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | orFeat y C₁ C₂ h =>
    rcases ex2_mem_featMem h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · obtain ⟨rfl, rfl⟩ := LEConcept.or.inj ‹_›
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, example2Completion,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
    · cases h
    · cases h
    · cases h
  | compatBoxFeat b r y h =>
    have hyb : b = .orig () ∧ y = .orig () := by
      rcases ex2_mem_incRel h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
          ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨rfl, h1⟩
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · have h2 := congrArg TableauFeat.unBox? h1; simp at h2
      · exact ⟨rfl, (TableauFeat.box_inj.1 h1).2⟩
    rcases hyb with ⟨rfl, rfl⟩; cases r
    simp [Finset.singleton_subset_iff, example2Completion]
  | compatDiaFeat b r y h =>
    exfalso
    rcases ex2_mem_incRel h with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
        ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2C₁ h1
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2C₂ h1
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2Disj h1
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2Disj h1
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2Disj h1
    · exact TableauFeat.boxBlack_ne_classFeat r y ex2Disj h1
    · exact TableauFeat.boxBlack_ne_orig r y () h1
    · exact TableauFeat.boxBlack_ne_orig r y () h1
    · exact TableauFeat.box_ne_boxBlack () (.orig ()) r y h1.symm
  | boxRule b r C y h1 _ =>
    rcases ex2_mem_objMem h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | diaRule y r C b h1 _ =>
    rcases ex2_mem_featMem h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | compatDiaObj r b y h =>
    exfalso
    rcases ex2_mem_incRel h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · exact TableauObj.dia_ne_orig r b () h1
    · have h2 := congrArg TableauObj.unDia? h1; simp at h2
    · exact TableauObj.diaBlack_ne_dia () (.orig ()) r b h1.symm
    · exact TableauObj.dia_ne_orig r b () h1
  | compatBoxObj r b y h =>
    have hb : b = .orig () ∧ y = .orig () := by
      rcases ex2_mem_incRel h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
          ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2C₁ h1)
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2C₂ h1)
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2Disj h1)
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2C₁ h1)
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2C₂ h1)
      · exact False.elim (TableauObj.diaBlack_ne_orig r b () h1)
      · exact False.elim (TableauObj.diaBlack_ne_classObj r b ex2C₁ h1)
      · exact ⟨(TableauObj.diaBlack_inj.1 h1).2, rfl⟩
      · exact False.elim (TableauObj.diaBlack_ne_orig r b () h1)
    rcases hb with ⟨rfl, rfl⟩; cases r
    simp [Finset.singleton_subset_iff, example2Completion]
  | andObjInv _ _ _ _ _ hocc =>
    rw [example2Completion_occurringConcepts] at hocc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hocc
    rcases hocc with h | h | h <;> cases h
  | orFeatInv y C₁ C₂ h1 h2 hocc =>
    rw [example2Completion_occurringConcepts] at hocc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hocc
    rcases hocc with h | h | h
    · cases h
    · cases h
    · simp only [ex2Disj, LEConcept.or.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hy : y = .classFeat ex2Disj := by
        rcases ex2_mem_featMem h1 with
          ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
        · rcases ex2_mem_featMem h2 with
            ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
            simp [ex2C₁, ex2C₂, ex2Disj] at h2a h2b
        · simp [ex2C₁, ex2C₂] at h
        · exact rfl
        · exact rfl
        · simp [ex2C₁, ex2C₂] at h
        · rcases ex2_mem_featMem h2 with
            ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
            simp [ex2C₁, ex2C₂, ex2Disj] at h2a h2b
      subst hy
      simp [Finset.singleton_subset_iff, example2Completion]
  | adjBox b r y h =>
    rcases ex2_mem_boxRel h with ⟨rfl, rfl⟩; cases r
    simp [Finset.insert_subset_iff, example2Completion]
  | adjDia y r b h =>
    exact False.elim (ex2_not_mem_diaRel h)
  | negObj b C h =>
    rcases ex2_mem_negObj h with ⟨rfl, rfl⟩
    simp [Finset.singleton_subset_iff, example2Completion]
  | negFeat y C h =>
    exact False.elim (ex2_not_mem_negFeat h)
  | appendFeat b C h =>
    rcases ex2_mem_incRel h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ |
        ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauFeat.classFeat_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · exact absurd h1.symm (TableauFeat.orig_ne_classFeat _ _)
    · exact absurd h1.symm (TableauFeat.orig_ne_classFeat _ _)
    · have h2 := (TableauFeat.unBox?_eq_some_iff (.classFeat C) (.orig ()) ()).2 h1
      cases C <;> simp at h2
  | appendObj C y h =>
    rcases ex2_mem_incRel h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
        ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · exact absurd h1.symm (TableauObj.orig_ne_classObj _ _)
    · cases TableauObj.classObj_inj.1 h1.symm
      simp [Finset.singleton_subset_iff, example2Completion]
    · exact absurd h1.symm (TableauObj.diaBlack_ne_classObj _ _ _)
    · exact absurd h1.symm (TableauObj.orig_ne_classObj _ _)

private lemma ex2_clashFree : ¬ HasClash example2Completion := by
  rintro ⟨β, hp, hn⟩
  simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.neg.injEq,
    LEPosAssertion.rel.injEq, reduceCtorEq, false_or] at hn
  rcases hn with rfl | rfl
  · simp [example2Completion] at hp
  · simp only [example2Completion, Finset.mem_insert, Finset.mem_singleton, LEAssertion.pos.injEq,
      LEPosAssertion.rel.injEq, LERelTerm.incRel.injEq, reduceCtorEq, false_or, or_false] at hp
    rcases hp with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ |
        ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · simp [ex2C₁, ex2C₂] at h1
    · exact absurd h0 (TableauObj.orig_ne_classObj _ _)
    · simp [ex2C₁, ex2C₂, ex2Disj] at h1
    · simp [ex2C₁, ex2C₂, ex2Disj] at h1
    · simp [ex2C₁, ex2C₂, ex2Disj] at h1
    · simp [ex2C₁, ex2C₂, ex2Disj] at h1
    · exact absurd h1.symm (TableauFeat.orig_ne_classFeat _ _)
    · exact absurd h1.symm (TableauFeat.orig_ne_classFeat _ _)
    · have h2 := (TableauFeat.unBox?_eq_some_iff (.classFeat ex2C₂) (.orig ()) ()).2 h1
      simp [ex2C₂] at h2

private lemma ex2_step {A₀ A₁ added : TableauABox Unit Unit Unit Unit ExConcept}
    (hE : TableauExpansion A₀ A₁) (hrule : TableauRuleApplies A₁ added) :
    ∃ A₂, TableauExpansion A₀ A₂ ∧ A₁ ⊆ A₂ ∧ A₂ = A₁ ∪ added :=
  ⟨A₁ ∪ added, hE.tail ⟨added, hrule, rfl⟩, Finset.subset_union_left, rfl⟩

/-- `example2Completion` is a complete (saturated and clash-free) tableau expansion of
`embedABox example2ABox`. -/
theorem example2Completion_expansion_and_complete :
    TableauExpansion (embedABox example2ABox) example2Completion ∧
      IsCompleteTableau example2Completion := by
  refine ⟨?_, ex2_saturated, ex2_clashFree⟩
  obtain ⟨A₀, hA0⟩ : ∃ A₀, A₀ = embedABox example2ABox := ⟨_, rfl⟩
  have hA0_eq : A₀ = {
      .neg (.rel (.incRel (.orig ()) (.orig ()))),
      .pos (.featMem (.orig ()) ex2C₁),
      .neg (.objMem (.orig ()) ex2C₂),
      .pos (.objMem (.orig ()) ex2Disj),
      .pos (.rel (.boxRel (.orig ()) () (.orig ()))) } := by
    rw [hA0]; simp [example2ABox, ex2C₁, ex2C₂, ex2Disj, embedABox_singleton]
  have m0_0 : LEAssertion.neg (.rel (.incRel (.orig ()) (.orig ()))) ∈ A₀ := by
    rw [hA0_eq]; exact Finset.mem_insert_self _ _
  have m0_1 : LEAssertion.pos (.featMem (.orig ()) ex2C₁) ∈ A₀ := by
    rw [hA0_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m0_2 : LEAssertion.neg (.objMem (.orig ()) ex2C₂) ∈ A₀ := by
    rw [hA0_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m0_3 : LEAssertion.pos (.objMem (.orig ()) ex2Disj) ∈ A₀ := by
    rw [hA0_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have m0_4 : LEAssertion.pos (.rel (.boxRel (.orig ()) () (.orig ()))) ∈ A₀ := by
    rw [hA0_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hocc1 : ex2C₁ ∈ A₀.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨ex2C₁, by simp, .inr (.inl ⟨.orig (), m0_1⟩)⟩
  have hocc2 : ex2C₂ ∈ A₀.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨ex2C₂, by simp, .inr (.inr (.inl ⟨.orig (), m0_2⟩))⟩
  have hoccD : ex2Disj ∈ A₀.occurringConcepts :=
    LEABox.mem_occurringConcepts_iff.2 ⟨ex2Disj, by simp, .inl ⟨.orig (), m0_3⟩⟩
  obtain ⟨A₁, h1, s01, hA1⟩ := ex2_step Relation.ReflTransGen.refl (.create ex2C₁ hocc1)
  obtain ⟨A₂, h2, s12, hA2⟩ :=
    ex2_step h1 (.create ex2C₂ (LEABox.occurringConcepts_mono h1.subset hocc2))
  obtain ⟨A₃, h3, s23, hA3⟩ :=
    ex2_step h2 (.create ex2Disj (LEABox.occurringConcepts_mono h2.subset hoccD))
  have m1o : LEAssertion.pos (.objMem (.classObj ex2C₁) ex2C₁) ∈ A₁ := by
    rw [hA1]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have m1f : LEAssertion.pos (.featMem (.classFeat ex2C₁) ex2C₁) ∈ A₁ := by
    rw [hA1]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have m2o : LEAssertion.pos (.objMem (.classObj ex2C₂) ex2C₂) ∈ A₂ := by
    rw [hA2]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have m2f : LEAssertion.pos (.featMem (.classFeat ex2C₂) ex2C₂) ∈ A₂ := by
    rw [hA2]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have mDo : LEAssertion.pos (.objMem (.classObj ex2Disj) ex2Disj) ∈ A₃ := by
    rw [hA3]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have mDf : LEAssertion.pos (.featMem (.classFeat ex2Disj) ex2Disj) ∈ A₃ := by
    rw [hA3]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨A₄, h4, s34, hA4⟩ := ex2_step h3 (.basicI (.classObj ex2C₁) (.classFeat ex2C₁) ex2C₁
    (s23 (s12 m1o)) (s23 (s12 m1f)))
  obtain ⟨A₅, h5, s45, hA5⟩ := ex2_step h4 (.basicI (.classObj ex2C₂) (.classFeat ex2C₂) ex2C₂
    (s34 (s23 m2o)) (s34 (s23 m2f)))
  obtain ⟨A₆, h6, s56, hA6⟩ := ex2_step h5 (.basicI (.classObj ex2Disj) (.classFeat ex2Disj)
    ex2Disj (s45 (s34 mDo)) (s45 (s34 mDf)))
  obtain ⟨A₇, h7, s67, hA7⟩ := ex2_step h6
    (.orFeat (.classFeat ex2Disj) ex2C₁ ex2C₂ (s56 (s45 (s34 mDf))))
  have mDf1 : LEAssertion.pos (.featMem (.classFeat ex2Disj) ex2C₁) ∈ A₇ := by
    rw [hA7]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have mDf2 : LEAssertion.pos (.featMem (.classFeat ex2Disj) ex2C₂) ∈ A₇ := by
    rw [hA7]
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨A₈, h8, s78, hA8⟩ := ex2_step h7 (.basicI (.classObj ex2C₁) (.classFeat ex2Disj) ex2C₁
    (s67 (s56 (s45 (s34 (s23 (s12 m1o)))))) mDf1)
  obtain ⟨A₉, h9, s89, hA9⟩ := ex2_step h8 (.basicI (.classObj ex2C₂) (.classFeat ex2Disj) ex2C₂
    (s78 (s67 (s56 (s45 (s34 (s23 m2o)))))) (s78 mDf2))
  have mInc1D : LEAssertion.pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2Disj))) ∈ A₈ := by
    rw [hA8]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have mInc2D : LEAssertion.pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2Disj))) ∈ A₉ := by
    rw [hA9]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  obtain ⟨A₁₀, h10, s9_10, hA10⟩ := ex2_step h9
    (.appendFeat (.classObj ex2C₁) ex2Disj (s89 mInc1D))
  obtain ⟨A₁₁, h11, s10_11, hA11⟩ := ex2_step h10
    (.appendFeat (.classObj ex2C₂) ex2Disj (s9_10 mInc2D))
  obtain ⟨A₁₂, h12, s11_12, hA12⟩ := ex2_step h11 (.basicI (.orig ()) (.classFeat ex2Disj) ex2Disj
    (h11.subset m0_3) (s10_11 (s9_10 (s89 (s78 (s67 (s56 (s45 (s34 mDf)))))))))
  obtain ⟨A₁₃, h13, s12_13, hA13⟩ := ex2_step h12 (.basicI (.classObj ex2C₁) (.orig ()) ex2C₁
    (s11_12 (s10_11 (s9_10 (s89 (s78 (s67 (s56 (s45 (s34 (s23 (s12 m1o)))))))))))
    (h12.subset m0_1))
  obtain ⟨A₁₄, h14, s13_14, hA14⟩ := ex2_step h13
    (.adjBox (.orig ()) () (.orig ()) (h13.subset m0_4))
  obtain ⟨A₁₅, h15, s14_15, hA15⟩ := ex2_step h14
    (.negObj (.orig ()) ex2C₂ (h14.subset m0_2))
  have inC : ∀ {x}, (x = .neg (.rel (.incRel (.orig ()) (.orig ()))) ∨
      x = .pos (.featMem (.orig ()) ex2C₁) ∨
      x = .neg (.objMem (.orig ()) ex2C₂) ∨
      x = .pos (.objMem (.orig ()) ex2Disj) ∨
      x = .pos (.rel (.boxRel (.orig ()) () (.orig ()))) ∨
      x = .pos (.objMem (.classObj ex2C₁) ex2C₁) ∨
      x = .pos (.featMem (.classFeat ex2C₁) ex2C₁) ∨
      x = .pos (.objMem (.classObj ex2C₂) ex2C₂) ∨
      x = .pos (.featMem (.classFeat ex2C₂) ex2C₂) ∨
      x = .pos (.objMem (.classObj ex2Disj) ex2Disj) ∨
      x = .pos (.featMem (.classFeat ex2Disj) ex2Disj) ∨
      x = .pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2C₁))) ∨
      x = .pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2C₂))) ∨
      x = .pos (.rel (.incRel (.classObj ex2Disj) (.classFeat ex2Disj))) ∨
      x = .pos (.objMem (.classObj ex2C₁) ex2Disj) ∨
      x = .pos (.objMem (.classObj ex2C₂) ex2Disj) ∨
      x = .pos (.featMem (.classFeat ex2Disj) ex2C₁) ∨
      x = .pos (.featMem (.classFeat ex2Disj) ex2C₂) ∨
      x = .pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2Disj))) ∨
      x = .pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2Disj))) ∨
      x = .pos (.rel (.incRel (.orig ()) (.classFeat ex2Disj))) ∨
      x = .pos (.rel (.incRel (.classObj ex2C₁) (.orig ()))) ∨
      x = .pos (.rel (.incRel ((TableauObj.orig ()).diaBlack ()) (.orig ()))) ∨
      x = .pos (.rel (.incRel (.orig ()) ((TableauFeat.orig ()).box ()))) ∨
      x = .neg (.rel (.incRel (.orig ()) (.classFeat ex2C₂)))) →
      x ∈ example2Completion := by
    intro x hx
    unfold example2Completion
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hx
  have heq : A₁₅ = example2Completion := by
    refine Finset.Subset.antisymm ?_ ?_
    · have sub0 : A₀ ⊆ example2Completion := by
        rw [hA0_eq]
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨inC (.inl rfl), inC (.inr (.inl rfl)), inC (.inr (.inr (.inl rfl))),
          inC (.inr (.inr (.inr (.inl rfl)))), inC (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
      have sub1 : A₁ ⊆ example2Completion := by
        rw [hA1]; exact Finset.union_subset sub0
          (Finset.insert_subset (inC (by simp)) (Finset.singleton_subset_iff.2 (inC (by simp))))
      have sub2 : A₂ ⊆ example2Completion := by
        rw [hA2]; exact Finset.union_subset sub1
          (Finset.insert_subset (inC (by simp)) (Finset.singleton_subset_iff.2 (inC (by simp))))
      have sub3 : A₃ ⊆ example2Completion := by
        rw [hA3]; exact Finset.union_subset sub2
          (Finset.insert_subset (inC (by simp)) (Finset.singleton_subset_iff.2 (inC (by simp))))
      have sub4 : A₄ ⊆ example2Completion := by
        rw [hA4]; exact Finset.union_subset sub3 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub5 : A₅ ⊆ example2Completion := by
        rw [hA5]; exact Finset.union_subset sub4 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub6 : A₆ ⊆ example2Completion := by
        rw [hA6]; exact Finset.union_subset sub5 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub7 : A₇ ⊆ example2Completion := by
        rw [hA7]; exact Finset.union_subset sub6
          (Finset.insert_subset (inC (by simp)) (Finset.singleton_subset_iff.2 (inC (by simp))))
      have sub8 : A₈ ⊆ example2Completion := by
        rw [hA8]; exact Finset.union_subset sub7 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub9 : A₉ ⊆ example2Completion := by
        rw [hA9]; exact Finset.union_subset sub8 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub10 : A₁₀ ⊆ example2Completion := by
        rw [hA10]; exact Finset.union_subset sub9 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub11 : A₁₁ ⊆ example2Completion := by
        rw [hA11]; exact Finset.union_subset sub10 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub12 : A₁₂ ⊆ example2Completion := by
        rw [hA12]; exact Finset.union_subset sub11 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub13 : A₁₃ ⊆ example2Completion := by
        rw [hA13]; exact Finset.union_subset sub12 (Finset.singleton_subset_iff.2 (inC (by simp)))
      have sub14 : A₁₄ ⊆ example2Completion := by
        rw [hA14]; exact Finset.union_subset sub13
          (Finset.insert_subset (inC (by simp)) (Finset.singleton_subset_iff.2 (inC (by simp))))
      rw [hA15]; exact Finset.union_subset sub14 (Finset.singleton_subset_iff.2 (inC (by simp)))
    · have m4 : LEAssertion.pos (.rel (.incRel (.classObj ex2C₁) (.classFeat ex2C₁))) ∈ A₄ := by
        rw [hA4]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m5 : LEAssertion.pos (.rel (.incRel (.classObj ex2C₂) (.classFeat ex2C₂))) ∈ A₅ := by
        rw [hA5]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m6 : LEAssertion.pos (.rel (.incRel (.classObj ex2Disj) (.classFeat ex2Disj))) ∈ A₆ := by
        rw [hA6]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m10 : LEAssertion.pos (.objMem (.classObj ex2C₁) ex2Disj) ∈ A₁₀ := by
        rw [hA10]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m11 : LEAssertion.pos (.objMem (.classObj ex2C₂) ex2Disj) ∈ A₁₁ := by
        rw [hA11]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m12 : LEAssertion.pos (.rel (.incRel (.orig ()) (.classFeat ex2Disj))) ∈ A₁₂ := by
        rw [hA12]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m13 : LEAssertion.pos (.rel (.incRel (.classObj ex2C₁) (.orig ()))) ∈ A₁₃ := by
        rw [hA13]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have m14a : LEAssertion.pos (.rel (.incRel ((TableauObj.orig ()).diaBlack ()) (.orig ()))) ∈
          A₁₄ := by
        rw [hA14]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      have m14b : LEAssertion.pos (.rel (.incRel (.orig ()) ((TableauFeat.orig ()).box ()))) ∈
          A₁₄ := by
        rw [hA14]; exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have m15 : LEAssertion.neg (.rel (.incRel (.orig ()) (.classFeat ex2C₂))) ∈ A₁₅ := by
        rw [hA15]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      have s1_15 : A₁ ⊆ A₁₅ := s12.trans (s23.trans (s34.trans (s45.trans (s56.trans (s67.trans
        (s78.trans (s89.trans (s9_10.trans (s10_11.trans (s11_12.trans (s12_13.trans
        (s13_14.trans s14_15))))))))))))
      have s2_15 : A₂ ⊆ A₁₅ := s23.trans (s34.trans (s45.trans (s56.trans (s67.trans (s78.trans
        (s89.trans (s9_10.trans (s10_11.trans (s11_12.trans (s12_13.trans
        (s13_14.trans s14_15)))))))))))
      have s3_15 : A₃ ⊆ A₁₅ := s34.trans (s45.trans (s56.trans (s67.trans (s78.trans (s89.trans
        (s9_10.trans (s10_11.trans (s11_12.trans (s12_13.trans (s13_14.trans s14_15))))))))))
      have s4_15 : A₄ ⊆ A₁₅ := s45.trans (s56.trans (s67.trans (s78.trans (s89.trans (s9_10.trans
        (s10_11.trans (s11_12.trans (s12_13.trans (s13_14.trans s14_15)))))))))
      have s5_15 : A₅ ⊆ A₁₅ := s56.trans (s67.trans (s78.trans (s89.trans (s9_10.trans (s10_11.trans
        (s11_12.trans (s12_13.trans (s13_14.trans s14_15))))))))
      have s6_15 : A₆ ⊆ A₁₅ := s67.trans (s78.trans (s89.trans (s9_10.trans (s10_11.trans
        (s11_12.trans (s12_13.trans (s13_14.trans s14_15)))))))
      have s7_15 : A₇ ⊆ A₁₅ := s78.trans (s89.trans (s9_10.trans (s10_11.trans (s11_12.trans
        (s12_13.trans (s13_14.trans s14_15))))))
      have s8_15 : A₈ ⊆ A₁₅ := s89.trans (s9_10.trans (s10_11.trans (s11_12.trans (s12_13.trans
        (s13_14.trans s14_15)))))
      have s9_15 : A₉ ⊆ A₁₅ := s9_10.trans (s10_11.trans (s11_12.trans (s12_13.trans
        (s13_14.trans s14_15))))
      have s10_15 : A₁₀ ⊆ A₁₅ := s10_11.trans (s11_12.trans (s12_13.trans (s13_14.trans s14_15)))
      have s11_15 : A₁₁ ⊆ A₁₅ := s11_12.trans (s12_13.trans (s13_14.trans s14_15))
      have s12_15 : A₁₂ ⊆ A₁₅ := s12_13.trans (s13_14.trans s14_15)
      have s13_15 : A₁₃ ⊆ A₁₅ := s13_14.trans s14_15
      simp only [example2Completion, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      refine ⟨h15.subset m0_0, h15.subset m0_1, h15.subset m0_2, h15.subset m0_3, h15.subset m0_4,
        s1_15 m1o, s1_15 m1f, s2_15 m2o, s2_15 m2f,
        s3_15 mDo, s3_15 mDf, s4_15 m4, s5_15 m5, s6_15 m6,
        s10_15 m10, s11_15 m11, s7_15 mDf1, s7_15 mDf2,
        s8_15 mInc1D, s9_15 mInc2D, s12_15 m12, s13_15 m13,
        s14_15 m14a, s14_15 m14b, m15⟩
  rw [hA0] at h15
  exact heq ▸ h15

/-- `embedABox example2ABox` reaches a complete (saturated and clash-free) tableau expansion. -/
theorem example2_reaches_complete :
    ∃ A', TableauExpansion (embedABox example2ABox) A' ∧ IsCompleteTableau A' :=
  ⟨example2Completion, example2Completion_expansion_and_complete.1,
    example2Completion_expansion_and_complete.2⟩

end Examples

end Papers.arxiv_2307_09561
