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
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Tableau Termination, Saturation Decision Procedure, and Exponential Tableau Blowup

Develops the batch saturation scheduler and decision procedure for $\mathrm{LE}$-$\mathcal{ALC}$
ABox consistency, proves unconditional finite termination and uniqueness of the saturated tableau
expansion within `(tableauUniverse A).card + 1` rounds, defines syntactic ABox size via subformula
cardinalities, and refutes the polynomial step/constant bound on saturated tableaux via a concrete
DAG-shared nested-necessity family `expBlowupABox`.

## Main declarations

- `pendingBatch`: finite collection of all rule-conclusion sets applicable to a `TableauABox`.
- `isSaturated_iff_pendingBatch_subset`, `instDecidableIsSaturated`: decidable characterization of
  tableau saturation.
- `saturateTableau`, `saturateTableau_expansion`, `saturateTableau_isSaturated`,
  `saturateTableau_unique`, `exists_saturated_expansion`: terminating tableau saturation.
- `runTableauAlgorithm`, `runTableauAlgorithm_eq_true_iff`: clash-free saturation decision
  procedure.
- `LEConcept.size`, `LEPosAssertion.size`, `LEAssertion.size`, `LEABox.size`, `expBlowupABox`,
  `expBlowupABox_occurringConcepts_card_le`, `expBlowupABox_size_le`,
  `expBlowupABox_saturated_card_ge`, `expBlowupABox_not_polynomial_bounded`,
  `TableauDerivation`, `tableauDerivation_card_le`, `expBlowupABox_steps_not_polynomial_bounded`:
  syntactic ABox size and exponential lower bounds on tableau size and step count.

## Source correspondence

- `samplepaper.tex` (`arXiv:2307.09561v3`), Section 4 (Algorithm 1, lines 376–388) and
  Section 4.1: Definition 4 (lines 900–902) and Theorem 1 (lines 903–916).

## Formalization Notes

- Theorem 1 (`samplepaper.tex`, lines 903–916) asserts that Algorithm
  1 terminates in a number of steps polynomial in $size(\mathcal{A})$
  (Definition 4, where $size(a : C) = 1 + \lvert sub(C) \rvert$). Over two
  $\Box$-roles, the DAG-shared concept family `expBlowupConcept k` satisfies
  `(expBlowupABox k).size ≤ 3 * k + 2` while every saturated expansion of `expBlowupABox k`
  generates at least `2 ^ k` distinct object constants and assertions
  (`expBlowupABox_not_polynomial_bounded`), and every single-rule derivation reaching a saturated
  expansion requires super-polynomially many steps (`expBlowupABox_steps_not_polynomial_bounded`).
  Finite termination itself holds unconditionally within `(tableauUniverse A).card + 1` rounds
  (`exists_saturated_expansion`); see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2307_09561

public section

section SaturationAlgorithm

variable {OBJ FEAT RBox RDia ConceptName : Type*}
  [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
  [DecidableEq ConceptName]

/-- Rule conclusion sets triggered by a single concept `C ∈ A'.occurringConcepts` (`create`,
`andObjInv`, `orFeatInv`). -/
noncomputable def conceptBatch (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (C : LEConcept RBox RDia ConceptName) :
    Finset (TableauABox OBJ FEAT RBox RDia ConceptName) := by
  classical
  let base : Finset (TableauABox OBJ FEAT RBox RDia ConceptName) :=
    {{.pos (.objMem (.classObj C) C), .pos (.featMem (.classFeat C) C)}}
  exact match C with
    | .and C₁ C₂ =>
      base ∪ (A'.occurringObjs.filter fun b ↦
          .pos (.objMem b C₁) ∈ A' ∧ .pos (.objMem b C₂) ∈ A').image
        (fun b ↦ {.pos (.objMem b (.and C₁ C₂))})
    | .or C₁ C₂ =>
      base ∪ (A'.occurringFeats.filter fun y ↦
          .pos (.featMem y C₁) ∈ A' ∧ .pos (.featMem y C₂) ∈ A').image
        (fun y ↦ {.pos (.featMem y (.or C₁ C₂))})
    | .atom _ | .dia _ _ | .box _ _ => base

/-- Rule conclusion sets triggered by a single assertion `ψ ∈ A'`. -/
noncomputable def assertionBatch (A' : TableauABox OBJ FEAT RBox RDia ConceptName)
    (ψ : LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName) :
    Finset (TableauABox OBJ FEAT RBox RDia ConceptName) := by
  classical
  exact match ψ with
    | .pos (.objMem b C) =>
      let rBasic := (A'.occurringFeats.filter fun y ↦ .pos (.featMem y C) ∈ A').image
        (fun y ↦ {.pos (.rel (.incRel b y))})
      match C with
      | .and C₁ C₂ => rBasic ∪ {{.pos (.objMem b C₁), .pos (.objMem b C₂)}}
      | .box r C₀ =>
        rBasic ∪ (A'.occurringFeats.filter fun y ↦ .pos (.featMem y C₀) ∈ A').image
          (fun y ↦ {.pos (.rel (.boxRel b r y))})
      | .atom _ | .or _ _ | .dia _ _ => rBasic
    | .pos (.featMem y C) =>
      match C with
      | .or C₁ C₂ => {{.pos (.featMem y C₁), .pos (.featMem y C₂)}}
      | .dia r C₀ =>
        (A'.occurringObjs.filter fun b ↦ .pos (.objMem b C₀) ∈ A').image
          (fun b ↦ {.pos (.rel (.diaRel y r b))})
      | .atom _ | .and _ _ | .box _ _ => ∅
    | .pos (.rel (.incRel b y)) =>
      (match y.unBox? with
        | some (r, y₀) => {{.pos (.rel (.boxRel b r y₀))}}
        | none => ∅) ∪
      (match y.unBoxBlack? with
        | some (r, y₀) => {{.pos (.rel (.diaRel y₀ r b))}}
        | none => ∅) ∪
      (match b.unDia? with
        | some (r, b₀) => {{.pos (.rel (.diaRel y r b₀))}}
        | none => ∅) ∪
      (match b.unDiaBlack? with
        | some (r, b₀) => {{.pos (.rel (.boxRel b₀ r y))}}
        | none => ∅) ∪
      (match y.asClassFeat? with
        | some C => {{.pos (.objMem b C)}}
        | none => ∅) ∪
      (match b.asClassObj? with
        | some C => {{.pos (.featMem y C)}}
        | none => ∅)
    | .pos (.rel (.boxRel b r y)) =>
      {{.pos (.rel (.incRel (b.diaBlack r) y)), .pos (.rel (.incRel b (y.box r)))}}
    | .pos (.rel (.diaRel y r b)) =>
      {{.pos (.rel (.incRel (b.dia r) y)), .pos (.rel (.incRel b (y.boxBlack r)))}}
    | .neg (.objMem b C) => {{.neg (.rel (.incRel b (.classFeat C)))}}
    | .neg (.featMem y C) => {{.neg (.rel (.incRel (.classObj C) y))}}
    | .neg (.rel _) => ∅

/-- Finite collection of all rule conclusion sets applicable to `A'`. -/
noncomputable def pendingBatch (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    Finset (TableauABox OBJ FEAT RBox RDia ConceptName) := by
  classical
  exact A'.occurringConcepts.biUnion (conceptBatch A') ∪ A'.biUnion (assertionBatch A')

private lemma tableauRuleApplies_of_mem_conceptBatch
    {A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    {C : LEConcept RBox RDia ConceptName} (hC : C ∈ A'.occurringConcepts)
    (hmem : added ∈ conceptBatch A' C) : TableauRuleApplies A' added := by
  classical
  cases C with
  | atom _ | dia _ _ | box _ _ =>
    simp only [conceptBatch, Finset.mem_singleton] at hmem
    subst hmem
    exact .create _ hC
  | and C₁ C₂ =>
    simp only [conceptBatch, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hmem
    rcases hmem with rfl | ⟨b, ⟨_, h1, h2⟩, rfl⟩
    · exact .create _ hC
    · exact .andObjInv b C₁ C₂ h1 h2 hC
  | or C₁ C₂ =>
    simp only [conceptBatch, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter] at hmem
    rcases hmem with rfl | ⟨y, ⟨_, h1, h2⟩, rfl⟩
    · exact .create _ hC
    · exact .orFeatInv y C₁ C₂ h1 h2 hC

private lemma tableauRuleApplies_of_mem_assertionBatch
    {A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    {ψ : LEAssertion (TableauObj OBJ RBox RDia ConceptName)
      (TableauFeat FEAT RBox RDia ConceptName) RBox RDia ConceptName}
    (hψ : ψ ∈ A') (hmem : added ∈ assertionBatch A' ψ) : TableauRuleApplies A' added := by
  classical
  rcases ψ with (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩) | (⟨β⟩ | ⟨b, C⟩ | ⟨y, C⟩)
  · cases β with
    | boxRel b r y =>
      simp only [assertionBatch, Finset.mem_singleton] at hmem
      subst hmem
      exact .adjBox b r y hψ
    | diaRel y r b =>
      simp only [assertionBatch, Finset.mem_singleton] at hmem
      subst hmem
      exact .adjDia y r b hψ
    | incRel b y =>
      simp only [assertionBatch, Finset.mem_union] at hmem
      rcases hmem with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · cases hbox : y.unBox? with
        | none => simp [hbox] at h1
        | some p =>
          rcases p with ⟨r, y₀⟩
          simp only [hbox, Finset.mem_singleton] at h1
          subst h1
          rw [TableauFeat.unBox?_eq_some_iff] at hbox
          subst hbox
          exact .compatBoxFeat b r y₀ hψ
      · cases hbb : y.unBoxBlack? with
        | none => simp [hbb] at h2
        | some p =>
          rcases p with ⟨r, y₀⟩
          simp only [hbb, Finset.mem_singleton] at h2
          subst h2
          rw [TableauFeat.unBoxBlack?_eq_some_iff] at hbb
          subst hbb
          exact .compatDiaFeat b r y₀ hψ
      · cases hdia : b.unDia? with
        | none => simp [hdia] at h3
        | some p =>
          rcases p with ⟨r, b₀⟩
          simp only [hdia, Finset.mem_singleton] at h3
          subst h3
          rw [TableauObj.unDia?_eq_some_iff] at hdia
          subst hdia
          exact .compatDiaObj r b₀ y hψ
      · cases hdb : b.unDiaBlack? with
        | none => simp [hdb] at h4
        | some p =>
          rcases p with ⟨r, b₀⟩
          simp only [hdb, Finset.mem_singleton] at h4
          subst h4
          rw [TableauObj.unDiaBlack?_eq_some_iff] at hdb
          subst hdb
          exact .compatBoxObj r b₀ y hψ
      · cases hcf : y.asClassFeat? with
        | none => simp [hcf] at h5
        | some C =>
          simp only [hcf, Finset.mem_singleton] at h5
          subst h5
          rw [TableauFeat.asClassFeat?_eq_some_iff] at hcf
          subst hcf
          exact .appendFeat b C hψ
      · cases hco : b.asClassObj? with
        | none => simp [hco] at h6
        | some C =>
          simp only [hco, Finset.mem_singleton] at h6
          subst h6
          rw [TableauObj.asClassObj?_eq_some_iff] at hco
          subst hco
          exact .appendObj C y hψ
  · cases C with
    | atom _ | or _ _ | dia _ _ =>
      simp only [assertionBatch, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨y, ⟨_, hy⟩, rfl⟩
      exact .basicI b y _ hψ hy
    | and C₁ C₂ =>
      simp only [assertionBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_singleton] at hmem
      rcases hmem with ⟨y, ⟨_, hy⟩, rfl⟩ | rfl
      · exact .basicI b y _ hψ hy
      · exact .andObj b C₁ C₂ hψ
    | box r C₀ =>
      simp only [assertionBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨y, ⟨_, hy⟩, rfl⟩ | ⟨y, ⟨_, hy⟩, rfl⟩
      · exact .basicI b y _ hψ hy
      · exact .boxRule b r C₀ y hψ hy
  · cases C with
    | atom _ | and _ _ | box _ _ => simp [assertionBatch] at hmem
    | or C₁ C₂ =>
      simp only [assertionBatch, Finset.mem_singleton] at hmem
      subst hmem
      exact .orFeat y C₁ C₂ hψ
    | dia r C₀ =>
      simp only [assertionBatch, Finset.mem_image, Finset.mem_filter] at hmem
      rcases hmem with ⟨b, ⟨_, hb⟩, rfl⟩
      exact .diaRule y r C₀ b hψ hb
  · simp [assertionBatch] at hmem
  · simp only [assertionBatch, Finset.mem_singleton] at hmem
    subst hmem
    exact .negObj b C hψ
  · simp only [assertionBatch, Finset.mem_singleton] at hmem
    subst hmem
    exact .negFeat y C hψ

/-- Exact characterization: `TableauRuleApplies A' added` iff `added ∈ pendingBatch A'`. -/
theorem mem_pendingBatch_iff {A' added : TableauABox OBJ FEAT RBox RDia ConceptName} :
    added ∈ pendingBatch A' ↔ TableauRuleApplies A' added := by
  refine ⟨?_, ?_⟩
  · intro h
    simp only [pendingBatch, Finset.mem_union, Finset.mem_biUnion] at h
    rcases h with ⟨C, hC, hmem⟩ | ⟨ψ, hψ, hmem⟩
    · exact tableauRuleApplies_of_mem_conceptBatch hC hmem
    · exact tableauRuleApplies_of_mem_assertionBatch hψ hmem
  · intro h
    simp only [pendingBatch, Finset.mem_union, Finset.mem_biUnion]
    cases h with
    | create C hC =>
      refine Or.inl ⟨C, hC, ?_⟩
      cases C <;> simp [conceptBatch]
    | basicI b y C hb hy =>
      have hyocc : y ∈ A'.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hy, by simp⟩
      refine Or.inr ⟨.pos (.objMem b C), hb, ?_⟩
      cases C <;>
        simp only [assertionBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      · exact ⟨y, ⟨hyocc, hy⟩, rfl⟩
      · exact Or.inl ⟨y, ⟨hyocc, hy⟩, rfl⟩
      · exact ⟨y, ⟨hyocc, hy⟩, rfl⟩
      · exact ⟨y, ⟨hyocc, hy⟩, rfl⟩
      · exact Or.inl ⟨y, ⟨hyocc, hy⟩, rfl⟩
    | andObj b C₁ C₂ hb =>
      exact Or.inr ⟨.pos (.objMem b (.and C₁ C₂)), hb, by simp [assertionBatch]⟩
    | orFeat y C₁ C₂ hy =>
      exact Or.inr ⟨.pos (.featMem y (.or C₁ C₂)), hy, by simp [assertionBatch]⟩
    | compatBoxFeat b r y h =>
      exact Or.inr ⟨.pos (.rel (.incRel b (y.box r))), h, by simp [assertionBatch]⟩
    | compatDiaFeat b r y h =>
      have hub : (y.boxBlack r).unBoxBlack? = some (r, y) :=
        (TableauFeat.unBoxBlack?_eq_some_iff _ _ _).2 rfl
      exact Or.inr ⟨.pos (.rel (.incRel b (y.boxBlack r))), h, by simp [assertionBatch, hub]⟩
    | boxRule b r C y hb hy =>
      have hyocc : y ∈ A'.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, hy, by simp⟩
      refine Or.inr ⟨.pos (.objMem b (.box r C)), hb, ?_⟩
      simp only [assertionBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨y, ⟨hyocc, hy⟩, rfl⟩
    | diaRule y r C b hy hb =>
      have hbocc : b ∈ A'.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, hb, by simp⟩
      refine Or.inr ⟨.pos (.featMem y (.dia r C)), hy, ?_⟩
      simp only [assertionBatch, Finset.mem_image, Finset.mem_filter]
      exact ⟨b, ⟨hbocc, hb⟩, rfl⟩
    | compatDiaObj r b y h =>
      exact Or.inr ⟨.pos (.rel (.incRel (b.dia r) y)), h, by simp [assertionBatch]⟩
    | compatBoxObj r b y h =>
      have hub : (b.diaBlack r).unDiaBlack? = some (r, b) :=
        (TableauObj.unDiaBlack?_eq_some_iff _ _ _).2 rfl
      exact Or.inr ⟨.pos (.rel (.incRel (b.diaBlack r) y)), h, by simp [assertionBatch, hub]⟩
    | andObjInv b C₁ C₂ h1 h2 hocc =>
      have hbocc : b ∈ A'.occurringObjs := LEABox.mem_occurringObjs_iff.2 ⟨_, h1, by simp⟩
      refine Or.inl ⟨C₁.and C₂, hocc, ?_⟩
      simp only [conceptBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨b, ⟨hbocc, h1, h2⟩, rfl⟩
    | orFeatInv y C₁ C₂ h1 h2 hocc =>
      have hyocc : y ∈ A'.occurringFeats := LEABox.mem_occurringFeats_iff.2 ⟨_, h1, by simp⟩
      refine Or.inl ⟨C₁.or C₂, hocc, ?_⟩
      simp only [conceptBatch, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact Or.inr ⟨y, ⟨hyocc, h1, h2⟩, rfl⟩
    | adjBox b r y h =>
      exact Or.inr ⟨.pos (.rel (.boxRel b r y)), h, by simp [assertionBatch]⟩
    | adjDia y r b h =>
      exact Or.inr ⟨.pos (.rel (.diaRel y r b)), h, by simp [assertionBatch]⟩
    | negObj b C h =>
      exact Or.inr ⟨.neg (.objMem b C), h, by simp [assertionBatch]⟩
    | negFeat y C h =>
      exact Or.inr ⟨.neg (.featMem y C), h, by simp [assertionBatch]⟩
    | appendFeat b C h =>
      have hcf : (TableauFeat.classFeat C : TableauFeat FEAT RBox RDia ConceptName).asClassFeat? =
          some C := (TableauFeat.asClassFeat?_eq_some_iff _ _).2 rfl
      exact Or.inr ⟨.pos (.rel (.incRel b (.classFeat C))), h, by simp [assertionBatch, hcf]⟩
    | appendObj C y h =>
      have hco : (TableauObj.classObj C : TableauObj OBJ RBox RDia ConceptName).asClassObj? =
          some C := (TableauObj.asClassObj?_eq_some_iff _ _).2 rfl
      exact Or.inr ⟨.pos (.rel (.incRel (.classObj C) y)), h, by simp [assertionBatch, hco]⟩

/-- A `TableauABox` is saturated iff the union of `pendingBatch A'` is already contained in `A'`.
-/
theorem isSaturated_iff_pendingBatch_subset (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    IsSaturated A' ↔ (pendingBatch A').biUnion id ⊆ A' := by
  simp only [isSaturated_iff, ← mem_pendingBatch_iff, Finset.biUnion_subset, id_eq]

noncomputable instance instDecidableIsSaturated
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    Decidable (IsSaturated A') :=
  decidable_of_iff ((pendingBatch A').biUnion id ⊆ A') (isSaturated_iff_pendingBatch_subset A').symm

/-- Adjoining all pending rule conclusions in one pass forms a valid multi-step tableau expansion.
-/
theorem tableauExpansion_union_pendingBatch (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    TableauExpansion A' (A' ∪ (pendingBatch A').biUnion id) := by
  classical
  have hgen : ∀ B : Finset (TableauABox OBJ FEAT RBox RDia ConceptName),
      (∀ added ∈ B, TableauRuleApplies A' added) → TableauExpansion A' (A' ∪ B.biUnion id) := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      simpa using Relation.ReflTransGen.refl
    | insert a s ha ih =>
      intro hB
      have hexp := ih (fun x hx ↦ hB x (Finset.mem_insert_of_mem hx))
      have hrule : TableauRuleApplies (A' ∪ s.biUnion id) a :=
        (hB a (Finset.mem_insert_self a s)).mono Finset.subset_union_left
      have heq : A' ∪ (insert a s).biUnion id = (A' ∪ s.biUnion id) ∪ a := by
        ext x
        simp only [Finset.biUnion_insert, id_eq, Finset.mem_union]
        tauto
      rw [heq]
      exact hexp.tail ⟨a, hrule, rfl⟩
  exact hgen (pendingBatch A') (fun _ h ↦ mem_pendingBatch_iff.1 h)

/-- Fuel-bounded saturation loop applying `pendingBatch` passes until a fixed point is reached. -/
noncomputable def saturateFuel : ℕ → TableauABox OBJ FEAT RBox RDia ConceptName →
    TableauABox OBJ FEAT RBox RDia ConceptName
  | 0, A' => A'
  | fuel + 1, A' =>
    let next := A' ∪ (pendingBatch A').biUnion id
    if next = A' then A' else saturateFuel fuel next

private lemma saturateFuel_expansion (fuel : ℕ)
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    TableauExpansion A' (saturateFuel fuel A') := by
  induction fuel generalizing A' with
  | zero => exact Relation.ReflTransGen.refl
  | succ fuel ih =>
    dsimp only [saturateFuel]
    split_ifs with heq
    · exact Relation.ReflTransGen.refl
    · exact (tableauExpansion_union_pendingBatch A').trans (ih _)

private lemma saturateFuel_saturated_or_card_ge (fuel : ℕ)
    (A' : TableauABox OBJ FEAT RBox RDia ConceptName) :
    IsSaturated (saturateFuel fuel A') ∨ A'.card + fuel ≤ (saturateFuel fuel A').card := by
  induction fuel generalizing A' with
  | zero => dsimp only [saturateFuel]; exact Or.inr (by omega)
  | succ fuel ih =>
    dsimp only [saturateFuel]
    split_ifs with heq
    · left
      rw [isSaturated_iff_pendingBatch_subset]
      intro x hx
      have hmem : x ∈ A' ∪ (pendingBatch A').biUnion id := Finset.mem_union_right _ hx
      rwa [heq] at hmem
    · have hssub : A' ⊂ A' ∪ (pendingBatch A').biUnion id :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm heq⟩
      have hlt : A'.card < (A' ∪ (pendingBatch A').biUnion id).card := Finset.card_lt_card hssub
      rcases ih (A' ∪ (pendingBatch A').biUnion id) with hsat | hcard
      · exact Or.inl hsat
      · exact Or.inr (by omega)

/-- Terminating saturation operator producing the canonical saturated tableau expansion of `A`. -/
noncomputable def saturateTableau (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    TableauABox OBJ FEAT RBox RDia ConceptName :=
  saturateFuel ((tableauUniverse A).card + 1) (embedABox A)

/-- `saturateTableau A` is a valid multi-step tableau expansion of `embedABox A`. -/
theorem saturateTableau_expansion (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    TableauExpansion (embedABox A) (saturateTableau A) :=
  saturateFuel_expansion _ _

/-- `saturateTableau A` is always saturated. -/
theorem saturateTableau_isSaturated (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    IsSaturated (saturateTableau A) := by
  rcases saturateFuel_saturated_or_card_ge ((tableauUniverse A).card + 1) (embedABox A) with
    hsat | hcard
  · exact hsat
  · exfalso
    have hle : (saturateTableau A).card ≤ (tableauUniverse A).card :=
      Finset.card_le_card (tableauExpansion_subset_tableauUniverse (saturateTableau_expansion A))
    change (saturateFuel ((tableauUniverse A).card + 1) (embedABox A)).card ≤
      (tableauUniverse A).card at hle
    omega

/-- Uniqueness of the saturated tableau expansion of `embedABox A`. -/
theorem saturateTableau_unique {A : LEABox OBJ FEAT RBox RDia ConceptName}
    {S : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hexp : TableauExpansion (embedABox A) S) (hsat : IsSaturated S) :
    S = saturateTableau A :=
  Finset.Subset.antisymm
    (tableauExpansion_subset_of_isSaturated hexp (saturateTableau_expansion A).subset
      (saturateTableau_isSaturated A))
    (tableauExpansion_subset_of_isSaturated (saturateTableau_expansion A) hexp.subset hsat)

/-- Every input ABox `A` admits a finite saturated tableau expansion. -/
theorem exists_saturated_expansion (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    ∃ S : TableauABox OBJ FEAT RBox RDia ConceptName,
      TableauExpansion (embedABox A) S ∧ IsSaturated S :=
  ⟨saturateTableau A, saturateTableau_expansion A, saturateTableau_isSaturated A⟩

/-- Boolean tableau decision procedure: saturates `embedABox A` and returns `true` iff the
resulting saturated expansion is clash-free. -/
noncomputable def runTableauAlgorithm (A : LEABox OBJ FEAT RBox RDia ConceptName) : Bool :=
  !decide (HasClash (saturateTableau A))

theorem runTableauAlgorithm_eq_true_iff (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    runTableauAlgorithm A = true ↔ IsCompleteTableau (saturateTableau A) := by
  rw [isCompleteTableau_iff]
  simp [runTableauAlgorithm, saturateTableau_isSaturated A]

end SaturationAlgorithm

section SizeAndExponentialBlowup

variable {OBJ FEAT RBox RDia ConceptName : Type*}

/-- Syntactic size of an $\mathrm{LE}$-$\mathcal{ALC}$ concept, defined as the cardinality
`C.subformulas.card` of its finite set of subformulas. -/
@[expose] def LEConcept.size [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (C : LEConcept RBox RDia ConceptName) : ℕ :=
  C.subformulas.card

/-- Definitional unfolding of `LEConcept.size` as `C.subformulas.card`. -/
theorem LEConcept.size_def [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (C : LEConcept RBox RDia ConceptName) :
    C.size = C.subformulas.card := rfl

@[simp] theorem LEConcept.size_atom [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (D : ConceptName) :
    (LEConcept.atom D : LEConcept RBox RDia ConceptName).size = 1 := by
  have h : (LEConcept.atom D : LEConcept RBox RDia ConceptName).subformulas = {.atom D} := by
    ext x; simp
  simp [LEConcept.size, h]

/-- Syntactic size of a positive ABox assertion: `1 + C.size` for concept assertions `a : C` and
`x :: C`, and `2` for relational assertions `β`. -/
@[expose] def LEPosAssertion.size [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName] :
    LEPosAssertion OBJ FEAT RBox RDia ConceptName → ℕ
  | .rel _ => 2
  | .objMem _ C | .featMem _ C => 1 + C.size

/-- Syntactic size of a signed ABox assertion: `1 + C.size` for positive or negated concept
assertions and `2` for positive or negated relational assertions. -/
@[expose] def LEAssertion.size [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName] :
    LEAssertion OBJ FEAT RBox RDia ConceptName → ℕ
  | .pos α | .neg α => α.size

@[simp] theorem LEAssertion.size_pos_rel [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (β : LERelTerm OBJ FEAT RBox RDia) :
    (LEAssertion.pos (.rel β) : LEAssertion OBJ FEAT RBox RDia ConceptName).size = 2 := rfl
@[simp] theorem LEAssertion.size_pos_objMem [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (a : OBJ) (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.objMem a C) : LEAssertion OBJ FEAT RBox RDia ConceptName).size =
      1 + C.size := rfl
@[simp] theorem LEAssertion.size_pos_featMem [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (x : FEAT) (C : LEConcept RBox RDia ConceptName) :
    (LEAssertion.pos (.featMem x C) : LEAssertion OBJ FEAT RBox RDia ConceptName).size =
      1 + C.size := rfl
@[simp] theorem LEAssertion.size_neg [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] (α : LEPosAssertion OBJ FEAT RBox RDia ConceptName) :
    (LEAssertion.neg α : LEAssertion OBJ FEAT RBox RDia ConceptName).size =
      (LEAssertion.pos α).size := rfl

/-- Total syntactic size `∑_{t ∈ A} t.size` of a finite ABox `A`. -/
@[expose] def LEABox.size [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) : ℕ :=
  A.sum LEAssertion.size

/-- Definitional unfolding of `LEABox.size` as `A.sum LEAssertion.size`. -/
theorem LEABox.size_def [DecidableEq RBox] [DecidableEq RDia] [DecidableEq ConceptName]
    (A : LEABox OBJ FEAT RBox RDia ConceptName) :
    A.size = A.sum LEAssertion.size := rfl

/-- Depth-`k` binary box DAG concept `C_0 = p`, `C_{k+1} = ([true] C_k) ⊓ ([false] C_k)` with only
`3 * k + 1` distinct subconcepts (`size(C_k) ≤ 3 * k + 1`) and box-depth `k`. -/
def expBlowupConcept : ℕ → LEConcept Bool Empty Unit
  | 0 => .atom ()
  | k + 1 => (LEConcept.box true (expBlowupConcept k)).and (.box false (expBlowupConcept k))

/-- Singleton ABox `{ () : expBlowupConcept k }` of size `size(A_k) ≤ 3 * k + 2` witnessing
exponential tableau blowup (`≥ 2 ^ k` distinct object constants and assertions). -/
def expBlowupABox (k : ℕ) : LEABox Unit Unit Bool Empty Unit :=
  { .pos (.objMem () (expBlowupConcept k)) }

theorem expBlowupConcept_boxDepth (k : ℕ) : (expBlowupConcept k).boxDepth = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [expBlowupConcept, ih]

theorem expBlowupConcept_subformulas_card_le (k : ℕ) :
    (expBlowupConcept k).subformulas.card ≤ 3 * k + 1 := by
  induction k with
  | zero =>
    have h0 : (expBlowupConcept 0).subformulas = {.atom ()} := by
      ext x; simp [expBlowupConcept]
    rw [h0]
    simp
  | succ k ih =>
    have hsub : (expBlowupConcept (k + 1)).subformulas =
        insert (expBlowupConcept (k + 1))
          (insert (LEConcept.box true (expBlowupConcept k))
            (insert (LEConcept.box false (expBlowupConcept k))
              (expBlowupConcept k).subformulas)) := by
      ext x
      simp only [expBlowupConcept, LEConcept.mem_subformulas_and, LEConcept.mem_subformulas_box,
        Finset.mem_insert]
      tauto
    rw [hsub]
    have h1 := Finset.card_insert_le (expBlowupConcept (k + 1))
      (insert (LEConcept.box true (expBlowupConcept k))
        (insert (LEConcept.box false (expBlowupConcept k)) (expBlowupConcept k).subformulas))
    have h2 := Finset.card_insert_le (LEConcept.box true (expBlowupConcept k))
      (insert (LEConcept.box false (expBlowupConcept k)) (expBlowupConcept k).subformulas)
    have h3 := Finset.card_insert_le (LEConcept.box false (expBlowupConcept k))
      (expBlowupConcept k).subformulas
    omega

/-- Linear bound `(expBlowupABox k).occurringConcepts.card ≤ 3 * k + 1` on the number of
distinct subconcepts in `expBlowupABox k`. -/
theorem expBlowupABox_occurringConcepts_card_le (k : ℕ) :
    (expBlowupABox k).occurringConcepts.card ≤ 3 * k + 1 := by
  have heq : (expBlowupABox k).occurringConcepts = (expBlowupConcept k).subformulas := by
    ext C
    simp [expBlowupABox]
  rw [heq]
  exact expBlowupConcept_subformulas_card_le k

/-- Linear upper bound `(expBlowupABox k).size ≤ 3 * k + 2` on the syntactic size of
`expBlowupABox k`. -/
theorem expBlowupABox_size_le (k : ℕ) :
    (expBlowupABox k).size ≤ 3 * k + 2 := by
  have heq : (expBlowupABox k).size = 1 + (expBlowupConcept k).subformulas.card := by
    simp [expBlowupABox, LEABox.size, LEConcept.size_def]
  have hle := expBlowupConcept_subformulas_card_le k
  omega

/-- Tableau object constant `♦_{r_1} ... ♦_{r_m} a` associated with a Boolean word `w`. -/
def expWordObj : List Bool → TableauObj Unit Bool Empty Unit
  | [] => .orig ()
  | r :: rs => (expWordObj rs).diaBlack r

theorem expWordObj_injective : Function.Injective expWordObj := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons r rs => exact False.elim (TableauObj.orig_ne_diaBlack _ _ _ h)
  | cons r₁ rs₁ ih =>
    intro w₂ h
    cases w₂ with
    | nil => exact False.elim (TableauObj.diaBlack_ne_orig _ _ _ h)
    | cons r₂ rs₂ =>
      obtain ⟨rfl, hrs⟩ := TableauObj.diaBlack_inj.1 h
      rw [ih hrs]

private lemma expBlowupABox_word_mem {k : ℕ}
    {S : TableauABox Unit Unit Bool Empty Unit}
    (hsub : embedABox (expBlowupABox k) ⊆ S) (hsat : IsSaturated S) :
    ∀ m ≤ k, ∀ w : List Bool, w.length = m →
      LEAssertion.pos (.objMem (expWordObj w) (expBlowupConcept (k - m))) ∈ S
  | 0, _, w, hw => by
    rw [List.length_eq_zero_iff] at hw
    subst hw
    simp only [Nat.sub_zero]
    exact hsub (mem_embedABox_iff.2
      ⟨.pos (.objMem () (expBlowupConcept k)), Finset.mem_singleton_self _, rfl⟩)
  | m + 1, hmk, w, hw => by
    rcases w with _ | ⟨r, w'⟩
    · simp at hw
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
    have hprev := expBlowupABox_word_mem hsub hsat m (Nat.le_of_succ_le hmk) w' hw
    have hsub_eq : k - m = (k - (m + 1)) + 1 := by omega
    rw [hsub_eq] at hprev
    have hbox_r : LEAssertion.pos
        (.objMem (expWordObj w') (.box r (expBlowupConcept (k - (m + 1))))) ∈ S := by
      cases r
      · exact (hsat.andObj_mem hprev).2
      · exact (hsat.andObj_mem hprev).1
    have hocc_next : expBlowupConcept (k - (m + 1)) ∈ S.occurringConcepts :=
      LEABox.mem_occurringConcepts_iff.2 ⟨expBlowupConcept (k - (m + 1) + 1),
        by simp [expBlowupConcept], .inl ⟨expWordObj w', hprev⟩⟩
    have hx_next := (hsat.create_mem hocc_next).2
    have hboxRel := hsat.boxRule_mem hbox_r hx_next
    have hadj := (hsat.adjBox_mem hboxRel).1
    exact hsat.appendFeat_mem hadj

/-- Every saturated expansion of `embedABox (expBlowupABox k)` contains at least `2 ^ k` distinct
object constants and `2 ^ k` assertions. -/
theorem expBlowupABox_saturated_card_ge (k : ℕ)
    {S : TableauABox Unit Unit Bool Empty Unit}
    (hsub : embedABox (expBlowupABox k) ⊆ S) (hsat : IsSaturated S) :
    2 ^ k ≤ S.occurringObjs.card ∧ 2 ^ k ≤ S.card := by
  let words : Finset (Fin k → Bool) := Finset.univ
  have hwords_card : words.card = 2 ^ k := by
    simp [words, Fintype.card_pi]
  let objImg : Finset (TableauObj Unit Bool Empty Unit) :=
    words.image (fun f ↦ expWordObj (List.ofFn f))
  let assImg : TableauABox Unit Unit Bool Empty Unit :=
    words.image (fun f ↦ .pos (.objMem (expWordObj (List.ofFn f)) (expBlowupConcept 0)))
  have hobj_inj : Set.InjOn (fun f : Fin k → Bool ↦ expWordObj (List.ofFn f)) words := by
    intro f₁ _ f₂ _ h
    exact List.ofFn_inj.1 (expWordObj_injective h)
  have hass_inj : Set.InjOn
      (fun f : Fin k → Bool ↦
        (LEAssertion.pos (.objMem (expWordObj (List.ofFn f)) (expBlowupConcept 0)) :
          LEAssertion (TableauObj Unit Bool Empty Unit)
            (TableauFeat Unit Bool Empty Unit) Bool Empty Unit)) words := by
    intro f₁ _ f₂ _ h
    simp only [LEAssertion.pos.injEq, LEPosAssertion.objMem.injEq, and_true] at h
    exact List.ofFn_inj.1 (expWordObj_injective h)
  have hobj_sub : objImg ⊆ S.occurringObjs := by
    intro b hb
    rcases Finset.mem_image.1 hb with ⟨f, _, rfl⟩
    have hmem := expBlowupABox_word_mem hsub hsat k le_rfl (List.ofFn f) List.length_ofFn
    exact LEABox.mem_occurringObjs_iff.2 ⟨_, hmem, by simp⟩
  have hass_sub : assImg ⊆ S := by
    intro ψ hψ
    rcases Finset.mem_image.1 hψ with ⟨f, _, rfl⟩
    have hmem := expBlowupABox_word_mem hsub hsat k le_rfl (List.ofFn f) List.length_ofFn
    simpa only [Nat.sub_self] using hmem
  refine ⟨?_, ?_⟩
  · rw [← hwords_card, ← Finset.card_image_of_injOn hobj_inj]
    exact Finset.card_le_card hobj_sub
  · rw [← hwords_card, ← Finset.card_image_of_injOn hass_inj]
    exact Finset.card_le_card hass_sub

private lemma sq_lt_two_pow_add_three : ∀ m : ℕ, m ^ 2 < 2 ^ (m + 3)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | m + 4 => by
    have ih := sq_lt_two_pow_add_three (m + 3)
    have hpow : 2 ^ (m + 4 + 3) = 2 ^ (m + 3 + 3) + 2 ^ (m + 3 + 3) := by
      rw [show m + 4 + 3 = (m + 3 + 3) + 1 by omega, pow_succ, Nat.mul_two]
    have hsq : (m + 4) ^ 2 ≤ (m + 3) ^ 2 + (m + 3) ^ 2 := by
      simp only [sq]
      have h1 : (m + 4) * (m + 4) = (m + 3) * (m + 3) + (2 * m + 7) := by ring
      have h2 : 2 * m + 7 ≤ (m + 3) * (m + 3) := by
        have h3 : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by ring
        have h4 : 0 ≤ m * m := Nat.zero_le _
        omega
      omega
    omega

/-- Super-polynomial lower bound on saturated tableau size: for every polynomial `C * s ^ d` in
`s = (expBlowupABox k).size`, there exists `k` whose canonical saturated tableau `saturateTableau`
introduces strictly more than `C * s ^ d` distinct object constants and assertions. -/
theorem expBlowupABox_not_polynomial_bounded (C d : ℕ) :
    ∃ k : ℕ,
      C * (expBlowupABox k).size ^ d <
        (saturateTableau (expBlowupABox k)).occurringObjs.card ∧
      C * (expBlowupABox k).size ^ d <
        (saturateTableau (expBlowupABox k)).card := by
  set m : ℕ := C + 3 * d + 8 with hm_def
  set k : ℕ := (d + 1) * m with hk_def
  refine ⟨k, ?_⟩
  have hconc : (expBlowupABox k).size ≤ m ^ 2 := by
    have h1 := expBlowupABox_size_le k
    have h2 : 3 * k + 2 ≤ (3 * d + 5) * m := by
      have hm2 : 2 ≤ m := by omega
      have hmul : 3 * k = (3 * d + 3) * m := by rw [hk_def]; ring
      have hstep : (3 * d + 3) * m + 2 * m = (3 * d + 5) * m := by ring
      omega
    have h3 : (3 * d + 5) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    have h4 : m * m = m ^ 2 := (sq m).symm
    omega
  have hbase : (expBlowupABox k).size ^ d ≤ 2 ^ ((m + 3) * d) := by
    calc (expBlowupABox k).size ^ d
      _ ≤ (m ^ 2) ^ d := Nat.pow_le_pow_left hconc d
      _ ≤ (2 ^ (m + 3)) ^ d := Nat.pow_le_pow_left (Nat.le_of_lt (sq_lt_two_pow_add_three m)) d
      _ = 2 ^ ((m + 3) * d) := (pow_mul 2 (m + 3) d).symm
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hexp : C + (m + 3) * d < k := by
    have hk : k = d * m + m := by rw [hk_def]; ring
    have hmd : (m + 3) * d = d * m + 3 * d := by ring
    omega
  have hpoly : C * (expBlowupABox k).size ^ d < 2 ^ k := by
    calc C * (expBlowupABox k).size ^ d
      _ ≤ C * 2 ^ ((m + 3) * d) := Nat.mul_le_mul_left C hbase
      _ < 2 ^ C * 2 ^ ((m + 3) * d) :=
        Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
      _ = 2 ^ (C + (m + 3) * d) := (pow_add 2 C ((m + 3) * d)).symm
      _ < 2 ^ k := Nat.pow_lt_pow_right (by omega) hexp
  have hsat := expBlowupABox_saturated_card_ge k
    (saturateTableau_expansion (expBlowupABox k)).subset
    (saturateTableau_isSaturated (expBlowupABox k))
  exact ⟨lt_of_lt_of_le hpoly hsat.1, lt_of_lt_of_le hpoly hsat.2⟩

/-- Exact `n`-step derivation `A₀ ⟶ⁿ A'` of single rule applications in Algorithm 1. -/
inductive TableauDerivation {OBJ FEAT RBox RDia ConceptName : Type*}
    [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName] :
    ℕ → TableauABox OBJ FEAT RBox RDia ConceptName →
      TableauABox OBJ FEAT RBox RDia ConceptName → Prop
  | refl (A' : TableauABox OBJ FEAT RBox RDia ConceptName) : TableauDerivation 0 A' A'
  | step {n : ℕ} {A₀ A₁ A₂ : TableauABox OBJ FEAT RBox RDia ConceptName} :
      TableauDerivation n A₀ A₁ → TableauStep A₁ A₂ → TableauDerivation (n + 1) A₀ A₂

private lemma tableauRuleApplies_card_le
    [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName]
    {A' added : TableauABox OBJ FEAT RBox RDia ConceptName}
    (hrule : TableauRuleApplies A' added) : added.card ≤ 2 := by
  cases hrule with
  | create _ _ | andObj _ _ _ | orFeat _ _ _ | adjBox _ _ _ | adjDia _ _ _ =>
      exact Finset.card_insert_le _ _ |>.trans (by simp)
  | basicI _ _ _ _ _ | compatBoxFeat _ _ _ _ | compatDiaFeat _ _ _ _ | boxRule _ _ _ _ _ _
  | diaRule _ _ _ _ _ _ | compatDiaObj _ _ _ _ | compatBoxObj _ _ _ _ | andObjInv _ _ _ _ _ _
  | orFeatInv _ _ _ _ _ _ | negObj _ _ _ | negFeat _ _ _ | appendFeat _ _ _
  | appendObj _ _ _ => simp

theorem tableauDerivation_subset
    [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName]
    {n : ℕ} {A₀ A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauDerivation n A₀ A') : A₀ ⊆ A' := by
  induction h with
  | refl _ => exact Finset.Subset.rfl
  | step _ hstep ih => exact ih.trans hstep.subset

/-- Every single-rule step adds at most `2` assertions, so `n` steps from `A₀` produce at most
`A₀.card + 2 * n` assertions. -/
theorem tableauDerivation_card_le
    [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName]
    {n : ℕ} {A₀ A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauDerivation n A₀ A') : A'.card ≤ A₀.card + 2 * n := by
  induction h with
  | refl _ => simp
  | @step _ _ A₁ _ _ hstep ih =>
      rcases hstep with ⟨added, hrule, rfl⟩
      have hadd := tableauRuleApplies_card_le hrule
      have hle := Finset.card_union_le A₁ added
      omega

private lemma tableauDerivation_to_reflTransGen
    [DecidableEq OBJ] [DecidableEq FEAT] [DecidableEq RBox] [DecidableEq RDia]
    [DecidableEq ConceptName]
    {n : ℕ} {A₀ A' : TableauABox OBJ FEAT RBox RDia ConceptName}
    (h : TableauDerivation n A₀ A') :
    Relation.ReflTransGen TableauStep A₀ A' := by
  induction h with
  | refl _ => exact Relation.ReflTransGen.refl
  | step _ hstep ih => exact ih.tail hstep

/-- Refutation of the polynomial step-count claim in Theorem 1 (`samplepaper.tex`, lines 903–905):
for every polynomial `C * s ^ d`, there exists `k` such that *any* `n`-step execution of Algorithm 1
from `embedABox (expBlowupABox k)` reaching a saturated tableau `S` requires strictly more than
`C * (expBlowupABox k).size ^ d` steps. -/
theorem expBlowupABox_steps_not_polynomial_bounded (C d : ℕ) :
    ∃ k : ℕ, ∀ (n : ℕ) (S : TableauABox Unit Unit Bool Empty Unit),
      TableauDerivation n (embedABox (expBlowupABox k)) S → IsSaturated S →
        C * (expBlowupABox k).size ^ d < n := by
  obtain ⟨k, _, hk⟩ := expBlowupABox_not_polynomial_bounded (2 * C + 2) d
  refine ⟨k, fun n S hderiv hsat ↦ ?_⟩
  have huniq : S = saturateTableau (expBlowupABox k) :=
    saturateTableau_unique (tableauDerivation_to_reflTransGen hderiv) hsat
  have hS_le := tableauDerivation_card_le hderiv
  rw [huniq] at hS_le
  have hemb_card : (embedABox (expBlowupABox k)).card ≤ 1 := by
    rw [expBlowupABox, embedABox_singleton]
    simp
  have hpow : 1 ≤ (expBlowupABox k).size ^ d := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · have hs : 1 ≤ (expBlowupABox k).size := by
        simp [expBlowupABox, LEABox.size, LEConcept.size_def]
      exact Nat.one_le_pow d _ hs
  have hpoly :
      2 * (C * (expBlowupABox k).size ^ d) + 2 ≤ (2 * C + 2) * (expBlowupABox k).size ^ d := by
    calc 2 * (C * (expBlowupABox k).size ^ d) + 2
      _ ≤ 2 * (C * (expBlowupABox k).size ^ d) + 2 * (expBlowupABox k).size ^ d := by omega
      _ = (2 * C + 2) * (expBlowupABox k).size ^ d := by ring
  omega

end SizeAndExponentialBlowup

end

end Papers.arxiv_2307_09561
