module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonielly Garcia Rodrigues, Eduardo Mario
   Dias, "Proofs of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic
   systems", arXiv:2308.12973 (v1), https://arxiv.org/abs/2308.12973v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.TermLogic.BooleanRelations

/-!
# Algebraic and Relational Representations of Categorical Propositions

This module formalizes Section 4 of Antonielly Garcia Rodrigues and Eduardo Mario Dias, *"Proofs
of valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems"*
(`arXiv:2308.12973v1`), under standard Lean axioms over arbitrary Boolean algebras
`[BooleanAlgebra B]` and power-set algebras `Set α`:

1. **Semicomplementary dyadic relations and De Morgan dualities**:
   - Characterizations, symmetry laws, and De Morgan complement dualities connecting conjointness
     (`BooleanAlgebra.Conjoint`), disjointness (`Disjoint`), exhaustiveness
     (`BooleanAlgebra.Exhaustive`), and exclusion (`BooleanAlgebra.Exclusionary`), together with
     `Set α` specializations.
2. **Algebraic representations with identity and non-identity**:
   - All 96 algebraic characterizations across the six column pairs (meet/`⊥`, join/`⊤`,
     meet/subject, join/subject, meet/predicative, join/predicative) for each of De Morgan's
     eight categorical relations (`CatI`, `CatE`, `CatO`, `CatA`, `CatOumlaut`, `CatAumlaut`,
     `CatIumlaut`, `CatEumlaut`), both as bundled equivalences (`catI_table1a`–`catEumlaut_table1a`)
     and individual cell theorems, plus `Set α` specializations.
3. **Single-symbol relational representations and relation-algebraic converses**:
   - All 56 single-symbol relational representations across the seven relational columns (plain,
     complemented negation, obverse, reverse, inverse, converse, contrapositive) for all eight
     categorical relations (`catI_table1b`–`catEumlaut_table1b` and individual cell theorems), the
     converse-of-obverse and converse-of-reverse equivalences, the eight relation-algebraic
     converse identities (`flip_catI`–`flip_catEumlaut`), and `Set α` specializations.
4. **Complement-free sublattice representations**:
   - The complement-free Hasse chain `⊥ ≤ b ⊓ c ≤ {b, c} ≤ b ⊔ c ≤ ⊤` (`sublattice_hasse_chain`),
     all complement-free meet and join representations for all eight categorical relations in both
     inclusion directions (`cat_table2_representations` and individual equivalences), and the
     characterizations of `b = ⊥` and `b ≠ ⊥`, plus `Set α` specializations.
5. **Identity, complementarity, monovalent collapse, laws of thought, and logical hexagon**:
   - Identity (`eq_iff_catA_and_catAumlaut'`, `eq_iff_compl_eq_compl`), complementarity
     (`compl_eq_iff_catE_and_catEumlaut`), monovalent collapse (`monovalent_collapse_iff`), all
     eight variants of the laws of thought (`lawsOfThought` and
     `lawsOfThought_iff_catA_self_and_catAumlaut_self`), and the logical hexagon of opposition
     without existential import (`logicalHexagon`, `logicalHexagon_symbolic`,
     `square_of_opposition_of_ne_bot`, `not_square_of_opposition_without_existential_import`, and
     `set_logicalHexagon`).

## Main declarations

- `Papers.arxiv_2308_12973.semicomplementary_de_morgan`,
  `Papers.arxiv_2308_12973.set_semicomplementary_iff`.
- `Papers.arxiv_2308_12973.catI_table1a` .. `Papers.arxiv_2308_12973.catEumlaut_table1a`,
  and individual cell theorems `catI_iff_inf_ne_bot` .. `catEumlaut_iff_sup_le_pred`.
- `Papers.arxiv_2308_12973.catI_table1b` .. `Papers.arxiv_2308_12973.catEumlaut_table1b`,
  `Papers.arxiv_2308_12973.flip_catI` .. `Papers.arxiv_2308_12973.flip_catEumlaut`,
  `Papers.arxiv_2308_12973.cat_flip_laws`, `Papers.arxiv_2308_12973.set_cat_table1b`, and
  individual cell theorems `catI_iff_plain` .. `catEumlaut_iff_contrapositive`.
- `Papers.arxiv_2308_12973.sublattice_hasse_chain`,
  `Papers.arxiv_2308_12973.catI_table2` .. `Papers.arxiv_2308_12973.catEumlaut_table2`,
  `Papers.arxiv_2308_12973.cat_table2_representations`,
  `Papers.arxiv_2308_12973.eq_bot_iff_catA_and_catE`,
  `Papers.arxiv_2308_12973.ne_bot_iff_catI_or_catO`.
- `Papers.arxiv_2308_12973.eq_iff_catA_and_catAumlaut'`,
  `Papers.arxiv_2308_12973.eq_iff_compl_eq_compl`,
  `Papers.arxiv_2308_12973.compl_eq_iff_catE_and_catEumlaut`,
  `Papers.arxiv_2308_12973.monovalent_collapse_iff`,
  `Papers.arxiv_2308_12973.lawsOfThought`,
  `Papers.arxiv_2308_12973.lawsOfThought_iff_catA_self_and_catAumlaut_self`,
  `Papers.arxiv_2308_12973.logicalHexagon`,
  `Papers.arxiv_2308_12973.logicalHexagon_symbolic`,
  `Papers.arxiv_2308_12973.square_of_opposition_of_ne_bot`,
  `Papers.arxiv_2308_12973.not_square_of_opposition_without_existential_import`,
  `Papers.arxiv_2308_12973.set_logicalHexagon`.

## Source correspondence

- `arXiv:2308.12973v1`, Section 4 (introductory identities and De Morgan laws):
  `semicomplementary_de_morgan`, `semicomplementary_symm`, `set_semicomplementary_iff`.
- `arXiv:2308.12973v1`, Section 4, Table 1a (`tab:relations_with_identity`):
  `catI_table1a`–`catEumlaut_table1a`, the 96 individual cell equivalences, and
  `set_catI_table1a`–`set_catEumlaut_table1a`.
- `arXiv:2308.12973v1`, Section 4, Table 1b (`tab:relations_with_single_symbol`) and relation
  converses: `catI_table1b`–`catEumlaut_table1b`, the 56 individual cell equivalences,
  `flip_catI`–`flip_catEumlaut`, `cat_flip_laws`, and `set_cat_single_symbol_iff`.
- `arXiv:2308.12973v1`, Section 4, Figure 7 and Table 2 (`tab:no_class_complementation`):
  `sublattice_hasse_chain`, `cat_table2_representations`, `eq_bot_iff_catA_and_catE`,
  `ne_bot_iff_catI_or_catO`, `set_sublattice_and_table2`.
- `arXiv:2308.12973v1`, Section 4, identity/complementarity/monovalent collapse, Table 3
  (`tab:laws_of_thought`), and Figure 8 (`fig:logical_hexagon-categorical_relations`):
  `eq_iff_catA_and_catAumlaut'`, `eq_iff_compl_eq_compl`, `compl_eq_iff_catE_and_catEumlaut`,
  `monovalent_collapse_iff`, `lawsOfThought`, `logicalHexagon`, `logicalHexagon_symbolic`,
  `square_of_opposition_of_ne_bot`, `not_square_of_opposition_without_existential_import`, and
  `set_logicalHexagon`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_12973

open PaperLib

/-! ### Semicomplementary Relations, De Morgan Laws, and Symmetry -/

section Semicomplementary

variable {B : Type*} [BooleanAlgebra B]

/-- De Morgan laws connecting conjointness, disjointness, exhaustiveness, and exclusion in a
Boolean algebra `B`. -/
theorem semicomplementary_de_morgan (b c : B) :
    (BooleanAlgebra.Conjoint b c ↔ BooleanAlgebra.Exclusionary bᶜ cᶜ) ∧
      (Disjoint b c ↔ BooleanAlgebra.Exhaustive bᶜ cᶜ) ∧
      (BooleanAlgebra.Exhaustive b c ↔ Disjoint bᶜ cᶜ) ∧
      (BooleanAlgebra.Exclusionary b c ↔ BooleanAlgebra.Conjoint bᶜ cᶜ) :=
  ⟨BooleanAlgebra.conjoint_iff_exclusionary_compl,
    BooleanAlgebra.disjoint_iff_exhaustive_compl,
    BooleanAlgebra.exhaustive_iff_disjoint_compl,
    BooleanAlgebra.exclusionary_iff_conjoint_compl⟩

/-- Symmetry of conjointness, disjointness, exhaustiveness, and exclusion in a Boolean algebra. -/
theorem semicomplementary_symm (b c : B) :
    (BooleanAlgebra.Conjoint b c ↔ BooleanAlgebra.Conjoint c b) ∧
      (Disjoint b c ↔ Disjoint c b) ∧
      (BooleanAlgebra.Exhaustive b c ↔ BooleanAlgebra.Exhaustive c b) ∧
      (BooleanAlgebra.Exclusionary b c ↔ BooleanAlgebra.Exclusionary c b) :=
  ⟨BooleanAlgebra.conjoint_comm, disjoint_comm,
    BooleanAlgebra.exhaustive_comm, BooleanAlgebra.exclusionary_comm⟩

/-- Power-set `Set α` characterizations of conjointness, disjointness, exhaustiveness, and
exclusion. -/
theorem set_semicomplementary_iff {α : Type*} (s t : Set α) :
    (BooleanAlgebra.Conjoint s t ↔ s ∩ t ≠ ∅) ∧
      (Disjoint s t ↔ s ∩ t = ∅) ∧
      (BooleanAlgebra.Exhaustive s t ↔ s ∪ t = Set.univ) ∧
      (BooleanAlgebra.Exclusionary s t ↔ s ∪ t ≠ Set.univ) := by
  simp [BooleanAlgebra.conjoint_iff, disjoint_iff,
    BooleanAlgebra.exhaustive_iff, BooleanAlgebra.exclusionary_iff]

end Semicomplementary

/-! ### Algebraic Representations with Identity and Non-Identity (96 Equivalences) -/

section Table1a

variable {B : Type*} [BooleanAlgebra B]

private lemma inf_eq_bot_iff_le_compl (x y : B) : x ⊓ y = ⊥ ↔ x ≤ yᶜ := by
  rw [← TermLogic.catA_iff_le, TermLogic.catA_def, compl_compl]

private lemma inf_eq_bot_c2a (x y : B) : x ⊓ y = ⊥ ↔ xᶜ ⊔ yᶜ = ⊤ := by
  rw [← compl_inf, compl_eq_top]

private lemma inf_eq_bot_c2b (x y : B) : x ⊓ y = ⊥ ↔ ⊤ ≤ xᶜ ⊔ yᶜ :=
  (inf_eq_bot_c2a x y).trans top_le_iff.symm

private lemma inf_eq_bot_c3a (x y : B) : x ⊓ y = ⊥ ↔ x ⊓ yᶜ = x :=
  (inf_eq_bot_iff_le_compl x y).trans inf_eq_left.symm

private lemma inf_eq_bot_c3b (x y : B) : x ⊓ y = ⊥ ↔ x ≤ x ⊓ yᶜ :=
  (inf_eq_bot_c3a x y).trans (le_antisymm_iff.trans (and_iff_right inf_le_left))

private lemma inf_eq_bot_c4a (x y : B) : x ⊓ y = ⊥ ↔ xᶜ ⊔ y = xᶜ := by
  rw [sup_eq_left, ← compl_le_compl_iff_le, compl_compl]
  exact inf_eq_bot_iff_le_compl x y

private lemma inf_eq_bot_c4b (x y : B) : x ⊓ y = ⊥ ↔ xᶜ ⊔ y ≤ xᶜ :=
  (inf_eq_bot_c4a x y).trans (le_antisymm_iff.trans (and_iff_left le_sup_left))

private lemma inf_eq_bot_c5a (x y : B) : x ⊓ y = ⊥ ↔ xᶜ ⊓ y = y := by
  rw [inf_eq_right, ← compl_le_compl_iff_le, compl_compl]
  exact inf_eq_bot_iff_le_compl x y

private lemma inf_eq_bot_c5b (x y : B) : x ⊓ y = ⊥ ↔ y ≤ xᶜ ⊓ y :=
  (inf_eq_bot_c5a x y).trans (le_antisymm_iff.trans (and_iff_right inf_le_right))

private lemma inf_eq_bot_c6a (x y : B) : x ⊓ y = ⊥ ↔ x ⊔ yᶜ = yᶜ :=
  (inf_eq_bot_iff_le_compl x y).trans sup_eq_right.symm

private lemma inf_eq_bot_c6b (x y : B) : x ⊓ y = ⊥ ↔ x ⊔ yᶜ ≤ yᶜ :=
  (inf_eq_bot_c6a x y).trans (le_antisymm_iff.trans (and_iff_left le_sup_right))

private lemma inf_ne_bot_c2a (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ ⊔ yᶜ ≠ ⊤ := (inf_eq_bot_c2a x y).not

private lemma inf_ne_bot_c2b (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ ⊔ yᶜ < ⊤ :=
  (inf_ne_bot_c2a x y).trans lt_top_iff_ne_top.symm

private lemma inf_ne_bot_c3a (x y : B) : x ⊓ y ≠ ⊥ ↔ x ⊓ yᶜ ≠ x := (inf_eq_bot_c3a x y).not

private lemma inf_ne_bot_c3b (x y : B) : x ⊓ y ≠ ⊥ ↔ x ⊓ yᶜ < x :=
  (inf_ne_bot_c3a x y).trans inf_le_left.lt_iff_ne.symm

private lemma inf_ne_bot_c4a (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ ⊔ y ≠ xᶜ := (inf_eq_bot_c4a x y).not

private lemma inf_ne_bot_c4b (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ < xᶜ ⊔ y :=
  (inf_ne_bot_c4a x y).trans (le_sup_left.lt_iff_ne.trans ne_comm).symm

private lemma inf_ne_bot_c5a (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ ⊓ y ≠ y := (inf_eq_bot_c5a x y).not

private lemma inf_ne_bot_c5b (x y : B) : x ⊓ y ≠ ⊥ ↔ xᶜ ⊓ y < y :=
  (inf_ne_bot_c5a x y).trans inf_le_right.lt_iff_ne.symm

private lemma inf_ne_bot_c6a (x y : B) : x ⊓ y ≠ ⊥ ↔ x ⊔ yᶜ ≠ yᶜ := (inf_eq_bot_c6a x y).not

private lemma inf_ne_bot_c6b (x y : B) : x ⊓ y ≠ ⊥ ↔ yᶜ < x ⊔ yᶜ :=
  (inf_ne_bot_c6a x y).trans (le_sup_right.lt_iff_ne.trans ne_comm).symm

/-! #### Row 1: `TermLogic.CatI b c` -/

/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and `⊥` (`≠`). -/
theorem catI_iff_inf_ne_bot (b c : B) : TermLogic.CatI b c ↔ b ⊓ c ≠ ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and `⊥` (`<`). -/
theorem catI_iff_bot_lt_inf (b c : B) : TermLogic.CatI b c ↔ ⊥ < b ⊓ c := bot_lt_iff_ne_bot.symm
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and `⊤` (`≠`). -/
theorem catI_iff_sup_ne_top (b c : B) : TermLogic.CatI b c ↔ bᶜ ⊔ cᶜ ≠ ⊤ := inf_ne_bot_c2a b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and `⊤` (`<`). -/
theorem catI_iff_sup_lt_top (b c : B) : TermLogic.CatI b c ↔ bᶜ ⊔ cᶜ < ⊤ := inf_ne_bot_c2b b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and subject `b` (`≠`). -/
theorem catI_iff_inf_ne_subj (b c : B) : TermLogic.CatI b c ↔ b ⊓ cᶜ ≠ b := inf_ne_bot_c3a b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and subject `b` (`<`). -/
theorem catI_iff_inf_lt_subj (b c : B) : TermLogic.CatI b c ↔ b ⊓ cᶜ < b := inf_ne_bot_c3b b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and subject `bᶜ` (`≠`). -/
theorem catI_iff_sup_ne_subj (b c : B) : TermLogic.CatI b c ↔ bᶜ ⊔ c ≠ bᶜ := inf_ne_bot_c4a b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and subject `bᶜ` (`<`). -/
theorem catI_iff_subj_lt_sup (b c : B) : TermLogic.CatI b c ↔ bᶜ < bᶜ ⊔ c := inf_ne_bot_c4b b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and predicative `c` (`≠`). -/
theorem catI_iff_inf_ne_pred (b c : B) : TermLogic.CatI b c ↔ bᶜ ⊓ c ≠ c := inf_ne_bot_c5a b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via meet and predicative `c` (`<`). -/
theorem catI_iff_inf_lt_pred (b c : B) : TermLogic.CatI b c ↔ bᶜ ⊓ c < c := inf_ne_bot_c5b b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and predicative `cᶜ` (`≠`). -/
theorem catI_iff_sup_ne_pred (b c : B) : TermLogic.CatI b c ↔ b ⊔ cᶜ ≠ cᶜ := inf_ne_bot_c6a b c
/-- Algebraic equivalence for `TermLogic.CatI b c` via join and predicative `cᶜ` (`<`). -/
theorem catI_iff_pred_lt_sup (b c : B) : TermLogic.CatI b c ↔ cᶜ < b ⊔ cᶜ := inf_ne_bot_c6b b c

/-- Bundled 12-way algebraic characterization of `TermLogic.CatI b c`. -/
theorem catI_table1a (b c : B) :
    (TermLogic.CatI b c ↔ b ⊓ c ≠ ⊥) ∧ (TermLogic.CatI b c ↔ ⊥ < b ⊓ c) ∧
      (TermLogic.CatI b c ↔ bᶜ ⊔ cᶜ ≠ ⊤) ∧ (TermLogic.CatI b c ↔ bᶜ ⊔ cᶜ < ⊤) ∧
      (TermLogic.CatI b c ↔ b ⊓ cᶜ ≠ b) ∧ (TermLogic.CatI b c ↔ b ⊓ cᶜ < b) ∧
      (TermLogic.CatI b c ↔ bᶜ ⊔ c ≠ bᶜ) ∧ (TermLogic.CatI b c ↔ bᶜ < bᶜ ⊔ c) ∧
      (TermLogic.CatI b c ↔ bᶜ ⊓ c ≠ c) ∧ (TermLogic.CatI b c ↔ bᶜ ⊓ c < c) ∧
      (TermLogic.CatI b c ↔ b ⊔ cᶜ ≠ cᶜ) ∧ (TermLogic.CatI b c ↔ cᶜ < b ⊔ cᶜ) :=
  ⟨catI_iff_inf_ne_bot b c, catI_iff_bot_lt_inf b c, catI_iff_sup_ne_top b c,
    catI_iff_sup_lt_top b c, catI_iff_inf_ne_subj b c, catI_iff_inf_lt_subj b c,
    catI_iff_sup_ne_subj b c, catI_iff_subj_lt_sup b c, catI_iff_inf_ne_pred b c,
    catI_iff_inf_lt_pred b c, catI_iff_sup_ne_pred b c, catI_iff_pred_lt_sup b c⟩

/-! #### Row 2: `TermLogic.CatE b c` -/

/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and `⊥` (`=`). -/
theorem catE_iff_inf_eq_bot (b c : B) : TermLogic.CatE b c ↔ b ⊓ c = ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and `⊥` (`≤`). -/
theorem catE_iff_inf_le_bot (b c : B) : TermLogic.CatE b c ↔ b ⊓ c ≤ ⊥ := le_bot_iff.symm
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and `⊤` (`=`). -/
theorem catE_iff_sup_eq_top (b c : B) : TermLogic.CatE b c ↔ bᶜ ⊔ cᶜ = ⊤ := inf_eq_bot_c2a b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and `⊤` (`≤`). -/
theorem catE_iff_top_le_sup (b c : B) : TermLogic.CatE b c ↔ ⊤ ≤ bᶜ ⊔ cᶜ := inf_eq_bot_c2b b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and subject `b` (`=`). -/
theorem catE_iff_inf_eq_subj (b c : B) : TermLogic.CatE b c ↔ b ⊓ cᶜ = b := inf_eq_bot_c3a b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and subject `b` (`≤`). -/
theorem catE_iff_subj_le_inf (b c : B) : TermLogic.CatE b c ↔ b ≤ b ⊓ cᶜ := inf_eq_bot_c3b b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and subject `bᶜ` (`=`). -/
theorem catE_iff_sup_eq_subj (b c : B) : TermLogic.CatE b c ↔ bᶜ ⊔ c = bᶜ := inf_eq_bot_c4a b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and subject `bᶜ` (`≤`). -/
theorem catE_iff_sup_le_subj (b c : B) : TermLogic.CatE b c ↔ bᶜ ⊔ c ≤ bᶜ := inf_eq_bot_c4b b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and predicative `c` (`=`). -/
theorem catE_iff_inf_eq_pred (b c : B) : TermLogic.CatE b c ↔ bᶜ ⊓ c = c := inf_eq_bot_c5a b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via meet and predicative `c` (`≤`). -/
theorem catE_iff_pred_le_inf (b c : B) : TermLogic.CatE b c ↔ c ≤ bᶜ ⊓ c := inf_eq_bot_c5b b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and predicative `cᶜ` (`=`). -/
theorem catE_iff_sup_eq_pred (b c : B) : TermLogic.CatE b c ↔ b ⊔ cᶜ = cᶜ := inf_eq_bot_c6a b c
/-- Algebraic equivalence for `TermLogic.CatE b c` via join and predicative `cᶜ` (`≤`). -/
theorem catE_iff_sup_le_pred (b c : B) : TermLogic.CatE b c ↔ b ⊔ cᶜ ≤ cᶜ := inf_eq_bot_c6b b c

/-- Bundled 12-way algebraic characterization of `TermLogic.CatE b c`. -/
theorem catE_table1a (b c : B) :
    (TermLogic.CatE b c ↔ b ⊓ c = ⊥) ∧ (TermLogic.CatE b c ↔ b ⊓ c ≤ ⊥) ∧
      (TermLogic.CatE b c ↔ bᶜ ⊔ cᶜ = ⊤) ∧ (TermLogic.CatE b c ↔ ⊤ ≤ bᶜ ⊔ cᶜ) ∧
      (TermLogic.CatE b c ↔ b ⊓ cᶜ = b) ∧ (TermLogic.CatE b c ↔ b ≤ b ⊓ cᶜ) ∧
      (TermLogic.CatE b c ↔ bᶜ ⊔ c = bᶜ) ∧ (TermLogic.CatE b c ↔ bᶜ ⊔ c ≤ bᶜ) ∧
      (TermLogic.CatE b c ↔ bᶜ ⊓ c = c) ∧ (TermLogic.CatE b c ↔ c ≤ bᶜ ⊓ c) ∧
      (TermLogic.CatE b c ↔ b ⊔ cᶜ = cᶜ) ∧ (TermLogic.CatE b c ↔ b ⊔ cᶜ ≤ cᶜ) :=
  ⟨catE_iff_inf_eq_bot b c, catE_iff_inf_le_bot b c, catE_iff_sup_eq_top b c,
    catE_iff_top_le_sup b c, catE_iff_inf_eq_subj b c, catE_iff_subj_le_inf b c,
    catE_iff_sup_eq_subj b c, catE_iff_sup_le_subj b c, catE_iff_inf_eq_pred b c,
    catE_iff_pred_le_inf b c, catE_iff_sup_eq_pred b c, catE_iff_sup_le_pred b c⟩

/-! #### Row 3: `TermLogic.CatO b c` -/

/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and `⊥` (`≠`). -/
theorem catO_iff_inf_ne_bot (b c : B) : TermLogic.CatO b c ↔ b ⊓ cᶜ ≠ ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and `⊥` (`<`). -/
theorem catO_iff_bot_lt_inf (b c : B) : TermLogic.CatO b c ↔ ⊥ < b ⊓ cᶜ := bot_lt_iff_ne_bot.symm
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and `⊤` (`≠`). -/
theorem catO_iff_sup_ne_top (b c : B) : TermLogic.CatO b c ↔ bᶜ ⊔ c ≠ ⊤ := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c2a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and `⊤` (`<`). -/
theorem catO_iff_sup_lt_top (b c : B) : TermLogic.CatO b c ↔ bᶜ ⊔ c < ⊤ := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c2b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and subject `b` (`≠`). -/
theorem catO_iff_inf_ne_subj (b c : B) : TermLogic.CatO b c ↔ b ⊓ c ≠ b := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c3a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and subject `b` (`<`). -/
theorem catO_iff_inf_lt_subj (b c : B) : TermLogic.CatO b c ↔ b ⊓ c < b := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c3b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and subject `bᶜ` (`≠`). -/
theorem catO_iff_sup_ne_subj (b c : B) : TermLogic.CatO b c ↔ bᶜ ⊔ cᶜ ≠ bᶜ := inf_ne_bot_c4a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and subject `bᶜ` (`<`). -/
theorem catO_iff_subj_lt_sup (b c : B) : TermLogic.CatO b c ↔ bᶜ < bᶜ ⊔ cᶜ := inf_ne_bot_c4b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and predicative `cᶜ` (`≠`). -/
theorem catO_iff_inf_ne_pred (b c : B) : TermLogic.CatO b c ↔ bᶜ ⊓ cᶜ ≠ cᶜ := inf_ne_bot_c5a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via meet and predicative `cᶜ` (`<`). -/
theorem catO_iff_inf_lt_pred (b c : B) : TermLogic.CatO b c ↔ bᶜ ⊓ cᶜ < cᶜ := inf_ne_bot_c5b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and predicative `c` (`≠`). -/
theorem catO_iff_sup_ne_pred (b c : B) : TermLogic.CatO b c ↔ b ⊔ c ≠ c := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c6a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatO b c` via join and predicative `c` (`<`). -/
theorem catO_iff_pred_lt_sup (b c : B) : TermLogic.CatO b c ↔ c < b ⊔ c := by
  rw [TermLogic.catO_def]; simpa only [compl_compl] using inf_ne_bot_c6b b cᶜ

/-- Bundled 12-way algebraic characterization of `TermLogic.CatO b c`. -/
theorem catO_table1a (b c : B) :
    (TermLogic.CatO b c ↔ b ⊓ cᶜ ≠ ⊥) ∧ (TermLogic.CatO b c ↔ ⊥ < b ⊓ cᶜ) ∧
      (TermLogic.CatO b c ↔ bᶜ ⊔ c ≠ ⊤) ∧ (TermLogic.CatO b c ↔ bᶜ ⊔ c < ⊤) ∧
      (TermLogic.CatO b c ↔ b ⊓ c ≠ b) ∧ (TermLogic.CatO b c ↔ b ⊓ c < b) ∧
      (TermLogic.CatO b c ↔ bᶜ ⊔ cᶜ ≠ bᶜ) ∧ (TermLogic.CatO b c ↔ bᶜ < bᶜ ⊔ cᶜ) ∧
      (TermLogic.CatO b c ↔ bᶜ ⊓ cᶜ ≠ cᶜ) ∧ (TermLogic.CatO b c ↔ bᶜ ⊓ cᶜ < cᶜ) ∧
      (TermLogic.CatO b c ↔ b ⊔ c ≠ c) ∧ (TermLogic.CatO b c ↔ c < b ⊔ c) :=
  ⟨catO_iff_inf_ne_bot b c, catO_iff_bot_lt_inf b c, catO_iff_sup_ne_top b c,
    catO_iff_sup_lt_top b c, catO_iff_inf_ne_subj b c, catO_iff_inf_lt_subj b c,
    catO_iff_sup_ne_subj b c, catO_iff_subj_lt_sup b c, catO_iff_inf_ne_pred b c,
    catO_iff_inf_lt_pred b c, catO_iff_sup_ne_pred b c, catO_iff_pred_lt_sup b c⟩

/-! #### Row 4: `TermLogic.CatA b c` -/

/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and `⊥` (`=`). -/
theorem catA_iff_inf_eq_bot (b c : B) : TermLogic.CatA b c ↔ b ⊓ cᶜ = ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and `⊥` (`≤`). -/
theorem catA_iff_inf_le_bot (b c : B) : TermLogic.CatA b c ↔ b ⊓ cᶜ ≤ ⊥ := le_bot_iff.symm
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and `⊤` (`=`). -/
theorem catA_iff_sup_eq_top (b c : B) : TermLogic.CatA b c ↔ bᶜ ⊔ c = ⊤ := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c2a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and `⊤` (`≤`). -/
theorem catA_iff_top_le_sup (b c : B) : TermLogic.CatA b c ↔ ⊤ ≤ bᶜ ⊔ c := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c2b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and subject `b` (`=`). -/
theorem catA_iff_inf_eq_subj (b c : B) : TermLogic.CatA b c ↔ b ⊓ c = b := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c3a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and subject `b` (`≤`). -/
theorem catA_iff_subj_le_inf (b c : B) : TermLogic.CatA b c ↔ b ≤ b ⊓ c := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c3b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and subject `bᶜ` (`=`). -/
theorem catA_iff_sup_eq_subj (b c : B) : TermLogic.CatA b c ↔ bᶜ ⊔ cᶜ = bᶜ := inf_eq_bot_c4a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and subject `bᶜ` (`≤`). -/
theorem catA_iff_sup_le_subj (b c : B) : TermLogic.CatA b c ↔ bᶜ ⊔ cᶜ ≤ bᶜ := inf_eq_bot_c4b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and predicative `cᶜ` (`=`). -/
theorem catA_iff_inf_eq_pred (b c : B) : TermLogic.CatA b c ↔ bᶜ ⊓ cᶜ = cᶜ := inf_eq_bot_c5a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via meet and predicative `cᶜ` (`≤`). -/
theorem catA_iff_pred_le_inf (b c : B) : TermLogic.CatA b c ↔ cᶜ ≤ bᶜ ⊓ cᶜ := inf_eq_bot_c5b b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and predicative `c` (`=`). -/
theorem catA_iff_sup_eq_pred (b c : B) : TermLogic.CatA b c ↔ b ⊔ c = c := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c6a b cᶜ
/-- Algebraic equivalence for `TermLogic.CatA b c` via join and predicative `c` (`≤`). -/
theorem catA_iff_sup_le_pred (b c : B) : TermLogic.CatA b c ↔ b ⊔ c ≤ c := by
  rw [TermLogic.catA_def]; simpa only [compl_compl] using inf_eq_bot_c6b b cᶜ

/-- Bundled 12-way algebraic characterization of `TermLogic.CatA b c`. -/
theorem catA_table1a (b c : B) :
    (TermLogic.CatA b c ↔ b ⊓ cᶜ = ⊥) ∧ (TermLogic.CatA b c ↔ b ⊓ cᶜ ≤ ⊥) ∧
      (TermLogic.CatA b c ↔ bᶜ ⊔ c = ⊤) ∧ (TermLogic.CatA b c ↔ ⊤ ≤ bᶜ ⊔ c) ∧
      (TermLogic.CatA b c ↔ b ⊓ c = b) ∧ (TermLogic.CatA b c ↔ b ≤ b ⊓ c) ∧
      (TermLogic.CatA b c ↔ bᶜ ⊔ cᶜ = bᶜ) ∧ (TermLogic.CatA b c ↔ bᶜ ⊔ cᶜ ≤ bᶜ) ∧
      (TermLogic.CatA b c ↔ bᶜ ⊓ cᶜ = cᶜ) ∧ (TermLogic.CatA b c ↔ cᶜ ≤ bᶜ ⊓ cᶜ) ∧
      (TermLogic.CatA b c ↔ b ⊔ c = c) ∧ (TermLogic.CatA b c ↔ b ⊔ c ≤ c) :=
  ⟨catA_iff_inf_eq_bot b c, catA_iff_inf_le_bot b c, catA_iff_sup_eq_top b c,
    catA_iff_top_le_sup b c, catA_iff_inf_eq_subj b c, catA_iff_subj_le_inf b c,
    catA_iff_sup_eq_subj b c, catA_iff_sup_le_subj b c, catA_iff_inf_eq_pred b c,
    catA_iff_pred_le_inf b c, catA_iff_sup_eq_pred b c, catA_iff_sup_le_pred b c⟩

/-! #### Row 5: `TermLogic.CatOumlaut b c` -/

/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and `⊥` (`≠`). -/
theorem catOumlaut_iff_inf_ne_bot (b c : B) : TermLogic.CatOumlaut b c ↔ bᶜ ⊓ c ≠ ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and `⊥` (`<`). -/
theorem catOumlaut_iff_bot_lt_inf (b c : B) : TermLogic.CatOumlaut b c ↔ ⊥ < bᶜ ⊓ c :=
  bot_lt_iff_ne_bot.symm
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and `⊤` (`≠`). -/
theorem catOumlaut_iff_sup_ne_top (b c : B) : TermLogic.CatOumlaut b c ↔ b ⊔ cᶜ ≠ ⊤ := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c2a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and `⊤` (`<`). -/
theorem catOumlaut_iff_sup_lt_top (b c : B) : TermLogic.CatOumlaut b c ↔ b ⊔ cᶜ < ⊤ := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c2b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and subject `bᶜ` (`≠`). -/
theorem catOumlaut_iff_inf_ne_subj (b c : B) : TermLogic.CatOumlaut b c ↔ bᶜ ⊓ cᶜ ≠ bᶜ :=
  inf_ne_bot_c3a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and subject `bᶜ` (`<`). -/
theorem catOumlaut_iff_inf_lt_subj (b c : B) : TermLogic.CatOumlaut b c ↔ bᶜ ⊓ cᶜ < bᶜ :=
  inf_ne_bot_c3b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and subject `b` (`≠`). -/
theorem catOumlaut_iff_sup_ne_subj (b c : B) : TermLogic.CatOumlaut b c ↔ b ⊔ c ≠ b := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c4a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and subject `b` (`<`). -/
theorem catOumlaut_iff_subj_lt_sup (b c : B) : TermLogic.CatOumlaut b c ↔ b < b ⊔ c := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c4b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and predicative `c` (`≠`). -/
theorem catOumlaut_iff_inf_ne_pred (b c : B) : TermLogic.CatOumlaut b c ↔ b ⊓ c ≠ c := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c5a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via meet and predicative `c` (`<`). -/
theorem catOumlaut_iff_inf_lt_pred (b c : B) : TermLogic.CatOumlaut b c ↔ b ⊓ c < c := by
  rw [TermLogic.catOumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c5b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and `cᶜ` (`≠`). -/
theorem catOumlaut_iff_sup_ne_pred (b c : B) : TermLogic.CatOumlaut b c ↔ bᶜ ⊔ cᶜ ≠ cᶜ :=
  inf_ne_bot_c6a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatOumlaut b c` via join and `cᶜ` (`<`). -/
theorem catOumlaut_iff_pred_lt_sup (b c : B) : TermLogic.CatOumlaut b c ↔ cᶜ < bᶜ ⊔ cᶜ :=
  inf_ne_bot_c6b bᶜ c

/-- Bundled 12-way algebraic characterization of `TermLogic.CatOumlaut b c`. -/
theorem catOumlaut_table1a (b c : B) :
    (TermLogic.CatOumlaut b c ↔ bᶜ ⊓ c ≠ ⊥) ∧ (TermLogic.CatOumlaut b c ↔ ⊥ < bᶜ ⊓ c) ∧
      (TermLogic.CatOumlaut b c ↔ b ⊔ cᶜ ≠ ⊤) ∧ (TermLogic.CatOumlaut b c ↔ b ⊔ cᶜ < ⊤) ∧
      (TermLogic.CatOumlaut b c ↔ bᶜ ⊓ cᶜ ≠ bᶜ) ∧ (TermLogic.CatOumlaut b c ↔ bᶜ ⊓ cᶜ < bᶜ) ∧
      (TermLogic.CatOumlaut b c ↔ b ⊔ c ≠ b) ∧ (TermLogic.CatOumlaut b c ↔ b < b ⊔ c) ∧
      (TermLogic.CatOumlaut b c ↔ b ⊓ c ≠ c) ∧ (TermLogic.CatOumlaut b c ↔ b ⊓ c < c) ∧
      (TermLogic.CatOumlaut b c ↔ bᶜ ⊔ cᶜ ≠ cᶜ) ∧ (TermLogic.CatOumlaut b c ↔ cᶜ < bᶜ ⊔ cᶜ) :=
  ⟨catOumlaut_iff_inf_ne_bot b c, catOumlaut_iff_bot_lt_inf b c, catOumlaut_iff_sup_ne_top b c,
    catOumlaut_iff_sup_lt_top b c, catOumlaut_iff_inf_ne_subj b c, catOumlaut_iff_inf_lt_subj b c,
    catOumlaut_iff_sup_ne_subj b c, catOumlaut_iff_subj_lt_sup b c, catOumlaut_iff_inf_ne_pred b c,
    catOumlaut_iff_inf_lt_pred b c, catOumlaut_iff_sup_ne_pred b c, catOumlaut_iff_pred_lt_sup b c⟩

/-! #### Row 6: `TermLogic.CatAumlaut b c` -/

/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and `⊥` (`=`). -/
theorem catAumlaut_iff_inf_eq_bot (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ⊓ c = ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and `⊥` (`≤`). -/
theorem catAumlaut_iff_inf_le_bot (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ⊓ c ≤ ⊥ :=
  le_bot_iff.symm
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and `⊤` (`=`). -/
theorem catAumlaut_iff_sup_eq_top (b c : B) : TermLogic.CatAumlaut b c ↔ b ⊔ cᶜ = ⊤ := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c2a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and `⊤` (`≤`). -/
theorem catAumlaut_iff_top_le_sup (b c : B) : TermLogic.CatAumlaut b c ↔ ⊤ ≤ b ⊔ cᶜ := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c2b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and subject `bᶜ` (`=`). -/
theorem catAumlaut_iff_inf_eq_subj (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ⊓ cᶜ = bᶜ :=
  inf_eq_bot_c3a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and subject `bᶜ` (`≤`). -/
theorem catAumlaut_iff_subj_le_inf (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ≤ bᶜ ⊓ cᶜ :=
  inf_eq_bot_c3b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and subject `b` (`=`). -/
theorem catAumlaut_iff_sup_eq_subj (b c : B) : TermLogic.CatAumlaut b c ↔ b ⊔ c = b := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c4a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and subject `b` (`≤`). -/
theorem catAumlaut_iff_sup_le_subj (b c : B) : TermLogic.CatAumlaut b c ↔ b ⊔ c ≤ b := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c4b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and predicative `c` (`=`). -/
theorem catAumlaut_iff_inf_eq_pred (b c : B) : TermLogic.CatAumlaut b c ↔ b ⊓ c = c := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c5a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via meet and predicative `c` (`≤`). -/
theorem catAumlaut_iff_pred_le_inf (b c : B) : TermLogic.CatAumlaut b c ↔ c ≤ b ⊓ c := by
  rw [TermLogic.catAumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c5b bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and `cᶜ` (`=`). -/
theorem catAumlaut_iff_sup_eq_pred (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ⊔ cᶜ = cᶜ :=
  inf_eq_bot_c6a bᶜ c
/-- Algebraic equivalence for `TermLogic.CatAumlaut b c` via join and `cᶜ` (`≤`). -/
theorem catAumlaut_iff_sup_le_pred (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ⊔ cᶜ ≤ cᶜ :=
  inf_eq_bot_c6b bᶜ c

/-- Bundled 12-way algebraic characterization of `TermLogic.CatAumlaut b c`. -/
theorem catAumlaut_table1a (b c : B) :
    (TermLogic.CatAumlaut b c ↔ bᶜ ⊓ c = ⊥) ∧ (TermLogic.CatAumlaut b c ↔ bᶜ ⊓ c ≤ ⊥) ∧
      (TermLogic.CatAumlaut b c ↔ b ⊔ cᶜ = ⊤) ∧ (TermLogic.CatAumlaut b c ↔ ⊤ ≤ b ⊔ cᶜ) ∧
      (TermLogic.CatAumlaut b c ↔ bᶜ ⊓ cᶜ = bᶜ) ∧ (TermLogic.CatAumlaut b c ↔ bᶜ ≤ bᶜ ⊓ cᶜ) ∧
      (TermLogic.CatAumlaut b c ↔ b ⊔ c = b) ∧ (TermLogic.CatAumlaut b c ↔ b ⊔ c ≤ b) ∧
      (TermLogic.CatAumlaut b c ↔ b ⊓ c = c) ∧ (TermLogic.CatAumlaut b c ↔ c ≤ b ⊓ c) ∧
      (TermLogic.CatAumlaut b c ↔ bᶜ ⊔ cᶜ = cᶜ) ∧ (TermLogic.CatAumlaut b c ↔ bᶜ ⊔ cᶜ ≤ cᶜ) :=
  ⟨catAumlaut_iff_inf_eq_bot b c, catAumlaut_iff_inf_le_bot b c, catAumlaut_iff_sup_eq_top b c,
    catAumlaut_iff_top_le_sup b c, catAumlaut_iff_inf_eq_subj b c, catAumlaut_iff_subj_le_inf b c,
    catAumlaut_iff_sup_eq_subj b c, catAumlaut_iff_sup_le_subj b c, catAumlaut_iff_inf_eq_pred b c,
    catAumlaut_iff_pred_le_inf b c, catAumlaut_iff_sup_eq_pred b c, catAumlaut_iff_sup_le_pred b c⟩

/-! #### Row 7: `TermLogic.CatIumlaut b c` -/

/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and `⊥` (`≠`). -/
theorem catIumlaut_iff_inf_ne_bot (b c : B) : TermLogic.CatIumlaut b c ↔ bᶜ ⊓ cᶜ ≠ ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and `⊥` (`<`). -/
theorem catIumlaut_iff_bot_lt_inf (b c : B) : TermLogic.CatIumlaut b c ↔ ⊥ < bᶜ ⊓ cᶜ :=
  bot_lt_iff_ne_bot.symm
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and `⊤` (`≠`). -/
theorem catIumlaut_iff_sup_ne_top (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊔ c ≠ ⊤ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c2a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and `⊤` (`<`). -/
theorem catIumlaut_iff_sup_lt_top (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊔ c < ⊤ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c2b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and subject `bᶜ` (`≠`). -/
theorem catIumlaut_iff_inf_ne_subj (b c : B) : TermLogic.CatIumlaut b c ↔ bᶜ ⊓ c ≠ bᶜ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c3a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and subject `bᶜ` (`<`). -/
theorem catIumlaut_iff_inf_lt_subj (b c : B) : TermLogic.CatIumlaut b c ↔ bᶜ ⊓ c < bᶜ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c3b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and subject `b` (`≠`). -/
theorem catIumlaut_iff_sup_ne_subj (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊔ cᶜ ≠ b := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c4a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and subject `b` (`<`). -/
theorem catIumlaut_iff_subj_lt_sup (b c : B) : TermLogic.CatIumlaut b c ↔ b < b ⊔ cᶜ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c4b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and `cᶜ` (`≠`). -/
theorem catIumlaut_iff_inf_ne_pred (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊓ cᶜ ≠ cᶜ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c5a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via meet and `cᶜ` (`<`). -/
theorem catIumlaut_iff_inf_lt_pred (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊓ cᶜ < cᶜ := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c5b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and predicative `c` (`≠`). -/
theorem catIumlaut_iff_sup_ne_pred (b c : B) : TermLogic.CatIumlaut b c ↔ bᶜ ⊔ c ≠ c := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c6a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatIumlaut b c` via join and predicative `c` (`<`). -/
theorem catIumlaut_iff_pred_lt_sup (b c : B) : TermLogic.CatIumlaut b c ↔ c < bᶜ ⊔ c := by
  rw [TermLogic.catIumlaut_def]; simpa only [compl_compl] using inf_ne_bot_c6b bᶜ cᶜ

/-- Bundled 12-way algebraic characterization of `TermLogic.CatIumlaut b c`. -/
theorem catIumlaut_table1a (b c : B) :
    (TermLogic.CatIumlaut b c ↔ bᶜ ⊓ cᶜ ≠ ⊥) ∧ (TermLogic.CatIumlaut b c ↔ ⊥ < bᶜ ⊓ cᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ b ⊔ c ≠ ⊤) ∧ (TermLogic.CatIumlaut b c ↔ b ⊔ c < ⊤) ∧
      (TermLogic.CatIumlaut b c ↔ bᶜ ⊓ c ≠ bᶜ) ∧ (TermLogic.CatIumlaut b c ↔ bᶜ ⊓ c < bᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ b ⊔ cᶜ ≠ b) ∧ (TermLogic.CatIumlaut b c ↔ b < b ⊔ cᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ b ⊓ cᶜ ≠ cᶜ) ∧ (TermLogic.CatIumlaut b c ↔ b ⊓ cᶜ < cᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ bᶜ ⊔ c ≠ c) ∧ (TermLogic.CatIumlaut b c ↔ c < bᶜ ⊔ c) :=
  ⟨catIumlaut_iff_inf_ne_bot b c, catIumlaut_iff_bot_lt_inf b c, catIumlaut_iff_sup_ne_top b c,
    catIumlaut_iff_sup_lt_top b c, catIumlaut_iff_inf_ne_subj b c, catIumlaut_iff_inf_lt_subj b c,
    catIumlaut_iff_sup_ne_subj b c, catIumlaut_iff_subj_lt_sup b c, catIumlaut_iff_inf_ne_pred b c,
    catIumlaut_iff_inf_lt_pred b c, catIumlaut_iff_sup_ne_pred b c, catIumlaut_iff_pred_lt_sup b c⟩

/-! #### Row 8: `TermLogic.CatEumlaut b c` -/

/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and `⊥` (`=`). -/
theorem catEumlaut_iff_inf_eq_bot (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ⊓ cᶜ = ⊥ := Iff.rfl
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and `⊥` (`≤`). -/
theorem catEumlaut_iff_inf_le_bot (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ⊓ cᶜ ≤ ⊥ :=
  le_bot_iff.symm
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and `⊤` (`=`). -/
theorem catEumlaut_iff_sup_eq_top (b c : B) : TermLogic.CatEumlaut b c ↔ b ⊔ c = ⊤ := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c2a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and `⊤` (`≤`). -/
theorem catEumlaut_iff_top_le_sup (b c : B) : TermLogic.CatEumlaut b c ↔ ⊤ ≤ b ⊔ c := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c2b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and subject `bᶜ` (`=`). -/
theorem catEumlaut_iff_inf_eq_subj (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ⊓ c = bᶜ := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c3a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and subject `bᶜ` (`≤`). -/
theorem catEumlaut_iff_subj_le_inf (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ≤ bᶜ ⊓ c := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c3b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and subject `b` (`=`). -/
theorem catEumlaut_iff_sup_eq_subj (b c : B) : TermLogic.CatEumlaut b c ↔ b ⊔ cᶜ = b := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c4a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and subject `b` (`≤`). -/
theorem catEumlaut_iff_sup_le_subj (b c : B) : TermLogic.CatEumlaut b c ↔ b ⊔ cᶜ ≤ b := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c4b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and `cᶜ` (`=`). -/
theorem catEumlaut_iff_inf_eq_pred (b c : B) : TermLogic.CatEumlaut b c ↔ b ⊓ cᶜ = cᶜ := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c5a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via meet and `cᶜ` (`≤`). -/
theorem catEumlaut_iff_pred_le_inf (b c : B) : TermLogic.CatEumlaut b c ↔ cᶜ ≤ b ⊓ cᶜ := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c5b bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and predicative `c` (`=`). -/
theorem catEumlaut_iff_sup_eq_pred (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ⊔ c = c := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c6a bᶜ cᶜ
/-- Algebraic equivalence for `TermLogic.CatEumlaut b c` via join and predicative `c` (`≤`). -/
theorem catEumlaut_iff_sup_le_pred (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ⊔ c ≤ c := by
  rw [TermLogic.catEumlaut_def]; simpa only [compl_compl] using inf_eq_bot_c6b bᶜ cᶜ

/-- Bundled 12-way algebraic characterization of `TermLogic.CatEumlaut b c`. -/
theorem catEumlaut_table1a (b c : B) :
    (TermLogic.CatEumlaut b c ↔ bᶜ ⊓ cᶜ = ⊥) ∧ (TermLogic.CatEumlaut b c ↔ bᶜ ⊓ cᶜ ≤ ⊥) ∧
      (TermLogic.CatEumlaut b c ↔ b ⊔ c = ⊤) ∧ (TermLogic.CatEumlaut b c ↔ ⊤ ≤ b ⊔ c) ∧
      (TermLogic.CatEumlaut b c ↔ bᶜ ⊓ c = bᶜ) ∧ (TermLogic.CatEumlaut b c ↔ bᶜ ≤ bᶜ ⊓ c) ∧
      (TermLogic.CatEumlaut b c ↔ b ⊔ cᶜ = b) ∧ (TermLogic.CatEumlaut b c ↔ b ⊔ cᶜ ≤ b) ∧
      (TermLogic.CatEumlaut b c ↔ b ⊓ cᶜ = cᶜ) ∧ (TermLogic.CatEumlaut b c ↔ cᶜ ≤ b ⊓ cᶜ) ∧
      (TermLogic.CatEumlaut b c ↔ bᶜ ⊔ c = c) ∧ (TermLogic.CatEumlaut b c ↔ bᶜ ⊔ c ≤ c) :=
  ⟨catEumlaut_iff_inf_eq_bot b c, catEumlaut_iff_inf_le_bot b c, catEumlaut_iff_sup_eq_top b c,
    catEumlaut_iff_top_le_sup b c, catEumlaut_iff_inf_eq_subj b c, catEumlaut_iff_subj_le_inf b c,
    catEumlaut_iff_sup_eq_subj b c, catEumlaut_iff_sup_le_subj b c, catEumlaut_iff_inf_eq_pred b c,
    catEumlaut_iff_pred_le_inf b c, catEumlaut_iff_sup_eq_pred b c, catEumlaut_iff_sup_le_pred b c⟩

/-! #### Power-Set `Set α` Specializations of Algebraic Representations -/

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of `CatI s t`. -/
theorem set_catI_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatI s t ↔ s ∩ t ≠ ∅) ∧ (TermLogic.CatI s t ↔ ∅ ⊂ s ∩ t) ∧
      (TermLogic.CatI s t ↔ sᶜ ∪ tᶜ ≠ Set.univ) ∧ (TermLogic.CatI s t ↔ sᶜ ∪ tᶜ ⊂ Set.univ) ∧
      (TermLogic.CatI s t ↔ s ∩ tᶜ ≠ s) ∧ (TermLogic.CatI s t ↔ s ∩ tᶜ ⊂ s) ∧
      (TermLogic.CatI s t ↔ sᶜ ∪ t ≠ sᶜ) ∧ (TermLogic.CatI s t ↔ sᶜ ⊂ sᶜ ∪ t) ∧
      (TermLogic.CatI s t ↔ sᶜ ∩ t ≠ t) ∧ (TermLogic.CatI s t ↔ sᶜ ∩ t ⊂ t) ∧
      (TermLogic.CatI s t ↔ s ∪ tᶜ ≠ tᶜ) ∧ (TermLogic.CatI s t ↔ tᶜ ⊂ s ∪ tᶜ) :=
  catI_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of `CatE s t`. -/
theorem set_catE_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatE s t ↔ s ∩ t = ∅) ∧ (TermLogic.CatE s t ↔ s ∩ t ⊆ ∅) ∧
      (TermLogic.CatE s t ↔ sᶜ ∪ tᶜ = Set.univ) ∧ (TermLogic.CatE s t ↔ Set.univ ⊆ sᶜ ∪ tᶜ) ∧
      (TermLogic.CatE s t ↔ s ∩ tᶜ = s) ∧ (TermLogic.CatE s t ↔ s ⊆ s ∩ tᶜ) ∧
      (TermLogic.CatE s t ↔ sᶜ ∪ t = sᶜ) ∧ (TermLogic.CatE s t ↔ sᶜ ∪ t ⊆ sᶜ) ∧
      (TermLogic.CatE s t ↔ sᶜ ∩ t = t) ∧ (TermLogic.CatE s t ↔ t ⊆ sᶜ ∩ t) ∧
      (TermLogic.CatE s t ↔ s ∪ tᶜ = tᶜ) ∧ (TermLogic.CatE s t ↔ s ∪ tᶜ ⊆ tᶜ) :=
  catE_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of `CatO s t`. -/
theorem set_catO_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatO s t ↔ s ∩ tᶜ ≠ ∅) ∧ (TermLogic.CatO s t ↔ ∅ ⊂ s ∩ tᶜ) ∧
      (TermLogic.CatO s t ↔ sᶜ ∪ t ≠ Set.univ) ∧ (TermLogic.CatO s t ↔ sᶜ ∪ t ⊂ Set.univ) ∧
      (TermLogic.CatO s t ↔ s ∩ t ≠ s) ∧ (TermLogic.CatO s t ↔ s ∩ t ⊂ s) ∧
      (TermLogic.CatO s t ↔ sᶜ ∪ tᶜ ≠ sᶜ) ∧ (TermLogic.CatO s t ↔ sᶜ ⊂ sᶜ ∪ tᶜ) ∧
      (TermLogic.CatO s t ↔ sᶜ ∩ tᶜ ≠ tᶜ) ∧ (TermLogic.CatO s t ↔ sᶜ ∩ tᶜ ⊂ tᶜ) ∧
      (TermLogic.CatO s t ↔ s ∪ t ≠ t) ∧ (TermLogic.CatO s t ↔ t ⊂ s ∪ t) :=
  catO_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of `CatA s t`. -/
theorem set_catA_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatA s t ↔ s ∩ tᶜ = ∅) ∧ (TermLogic.CatA s t ↔ s ∩ tᶜ ⊆ ∅) ∧
      (TermLogic.CatA s t ↔ sᶜ ∪ t = Set.univ) ∧ (TermLogic.CatA s t ↔ Set.univ ⊆ sᶜ ∪ t) ∧
      (TermLogic.CatA s t ↔ s ∩ t = s) ∧ (TermLogic.CatA s t ↔ s ⊆ s ∩ t) ∧
      (TermLogic.CatA s t ↔ sᶜ ∪ tᶜ = sᶜ) ∧ (TermLogic.CatA s t ↔ sᶜ ∪ tᶜ ⊆ sᶜ) ∧
      (TermLogic.CatA s t ↔ sᶜ ∩ tᶜ = tᶜ) ∧ (TermLogic.CatA s t ↔ tᶜ ⊆ sᶜ ∩ tᶜ) ∧
      (TermLogic.CatA s t ↔ s ∪ t = t) ∧ (TermLogic.CatA s t ↔ s ∪ t ⊆ t) :=
  catA_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of
`CatOumlaut s t`. -/
theorem set_catOumlaut_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatOumlaut s t ↔ sᶜ ∩ t ≠ ∅) ∧ (TermLogic.CatOumlaut s t ↔ ∅ ⊂ sᶜ ∩ t) ∧
      (TermLogic.CatOumlaut s t ↔ s ∪ tᶜ ≠ Set.univ) ∧
      (TermLogic.CatOumlaut s t ↔ s ∪ tᶜ ⊂ Set.univ) ∧
      (TermLogic.CatOumlaut s t ↔ sᶜ ∩ tᶜ ≠ sᶜ) ∧ (TermLogic.CatOumlaut s t ↔ sᶜ ∩ tᶜ ⊂ sᶜ) ∧
      (TermLogic.CatOumlaut s t ↔ s ∪ t ≠ s) ∧ (TermLogic.CatOumlaut s t ↔ s ⊂ s ∪ t) ∧
      (TermLogic.CatOumlaut s t ↔ s ∩ t ≠ t) ∧ (TermLogic.CatOumlaut s t ↔ s ∩ t ⊂ t) ∧
      (TermLogic.CatOumlaut s t ↔ sᶜ ∪ tᶜ ≠ tᶜ) ∧ (TermLogic.CatOumlaut s t ↔ tᶜ ⊂ sᶜ ∪ tᶜ) :=
  catOumlaut_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of
`CatAumlaut s t`. -/
theorem set_catAumlaut_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatAumlaut s t ↔ sᶜ ∩ t = ∅) ∧ (TermLogic.CatAumlaut s t ↔ sᶜ ∩ t ⊆ ∅) ∧
      (TermLogic.CatAumlaut s t ↔ s ∪ tᶜ = Set.univ) ∧
      (TermLogic.CatAumlaut s t ↔ Set.univ ⊆ s ∪ tᶜ) ∧
      (TermLogic.CatAumlaut s t ↔ sᶜ ∩ tᶜ = sᶜ) ∧ (TermLogic.CatAumlaut s t ↔ sᶜ ⊆ sᶜ ∩ tᶜ) ∧
      (TermLogic.CatAumlaut s t ↔ s ∪ t = s) ∧ (TermLogic.CatAumlaut s t ↔ s ∪ t ⊆ s) ∧
      (TermLogic.CatAumlaut s t ↔ s ∩ t = t) ∧ (TermLogic.CatAumlaut s t ↔ t ⊆ s ∩ t) ∧
      (TermLogic.CatAumlaut s t ↔ sᶜ ∪ tᶜ = tᶜ) ∧ (TermLogic.CatAumlaut s t ↔ sᶜ ∪ tᶜ ⊆ tᶜ) :=
  catAumlaut_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of
`CatIumlaut s t`. -/
theorem set_catIumlaut_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatIumlaut s t ↔ sᶜ ∩ tᶜ ≠ ∅) ∧ (TermLogic.CatIumlaut s t ↔ ∅ ⊂ sᶜ ∩ tᶜ) ∧
      (TermLogic.CatIumlaut s t ↔ s ∪ t ≠ Set.univ) ∧
      (TermLogic.CatIumlaut s t ↔ s ∪ t ⊂ Set.univ) ∧
      (TermLogic.CatIumlaut s t ↔ sᶜ ∩ t ≠ sᶜ) ∧ (TermLogic.CatIumlaut s t ↔ sᶜ ∩ t ⊂ sᶜ) ∧
      (TermLogic.CatIumlaut s t ↔ s ∪ tᶜ ≠ s) ∧ (TermLogic.CatIumlaut s t ↔ s ⊂ s ∪ tᶜ) ∧
      (TermLogic.CatIumlaut s t ↔ s ∩ tᶜ ≠ tᶜ) ∧ (TermLogic.CatIumlaut s t ↔ s ∩ tᶜ ⊂ tᶜ) ∧
      (TermLogic.CatIumlaut s t ↔ sᶜ ∪ t ≠ t) ∧ (TermLogic.CatIumlaut s t ↔ t ⊂ sᶜ ∪ t) :=
  catIumlaut_table1a s t

/-- Power-set `Set α` specialization of the 12-way algebraic characterization of
`CatEumlaut s t`. -/
theorem set_catEumlaut_table1a {α : Type*} (s t : Set α) :
    (TermLogic.CatEumlaut s t ↔ sᶜ ∩ tᶜ = ∅) ∧ (TermLogic.CatEumlaut s t ↔ sᶜ ∩ tᶜ ⊆ ∅) ∧
      (TermLogic.CatEumlaut s t ↔ s ∪ t = Set.univ) ∧
      (TermLogic.CatEumlaut s t ↔ Set.univ ⊆ s ∪ t) ∧
      (TermLogic.CatEumlaut s t ↔ sᶜ ∩ t = sᶜ) ∧ (TermLogic.CatEumlaut s t ↔ sᶜ ⊆ sᶜ ∩ t) ∧
      (TermLogic.CatEumlaut s t ↔ s ∪ tᶜ = s) ∧ (TermLogic.CatEumlaut s t ↔ s ∪ tᶜ ⊆ s) ∧
      (TermLogic.CatEumlaut s t ↔ s ∩ tᶜ = tᶜ) ∧ (TermLogic.CatEumlaut s t ↔ tᶜ ⊆ s ∩ tᶜ) ∧
      (TermLogic.CatEumlaut s t ↔ sᶜ ∪ t = t) ∧ (TermLogic.CatEumlaut s t ↔ sᶜ ∪ t ⊆ t) :=
  catEumlaut_table1a s t

end Table1a

/-! ### Single-Symbol Relational Representations (56 Equivalences) and Relation Converse -/

section Table1b

variable {B : Type*} [BooleanAlgebra B]

/-! #### Row 1: `TermLogic.CatI b c` -/

/-- Plain single-symbol representation of `TermLogic.CatI b c`: `BooleanAlgebra.Conjoint b c`. -/
theorem catI_iff_plain (b c : B) : TermLogic.CatI b c ↔ BooleanAlgebra.Conjoint b c := Iff.rfl
/-- Complemented single-symbol representation of `TermLogic.CatI b c`: `¬ Disjoint b c`. -/
theorem catI_iff_complemented (b c : B) : TermLogic.CatI b c ↔ ¬ Disjoint b c :=
  BooleanAlgebra.not_disjoint_iff_conjoint.symm
/-- Obverse single-symbol representation of `TermLogic.CatI b c`: `¬ b ≤ cᶜ`. -/
theorem catI_iff_obverse (b c : B) : TermLogic.CatI b c ↔ ¬ b ≤ cᶜ :=
  TermLogic.catI_iff_catO_compl.trans TermLogic.catO_iff_not_le
/-- Reverse single-symbol representation of `TermLogic.CatI b c`: `¬ c ≤ bᶜ`. -/
theorem catI_iff_reverse (b c : B) : TermLogic.CatI b c ↔ ¬ c ≤ bᶜ :=
  TermLogic.catI_comm.trans (catI_iff_obverse c b)
/-- Inverse single-symbol representation of `TermLogic.CatI b c`:
`BooleanAlgebra.Exclusionary bᶜ cᶜ`. -/
theorem catI_iff_inverse (b c : B) :
    TermLogic.CatI b c ↔ BooleanAlgebra.Exclusionary bᶜ cᶜ :=
  BooleanAlgebra.conjoint_iff_exclusionary_compl
/-- Converse single-symbol representation of `TermLogic.CatI b c`:
`BooleanAlgebra.Conjoint c b`. -/
theorem catI_iff_converse (b c : B) : TermLogic.CatI b c ↔ BooleanAlgebra.Conjoint c b :=
  TermLogic.catI_comm
/-- Contrapositive single-symbol representation of `TermLogic.CatI b c`:
`BooleanAlgebra.Exclusionary cᶜ bᶜ`. -/
theorem catI_iff_contrapositive (b c : B) :
    TermLogic.CatI b c ↔ BooleanAlgebra.Exclusionary cᶜ bᶜ :=
  TermLogic.catI_comm.trans BooleanAlgebra.conjoint_iff_exclusionary_compl

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatI b c`. -/
theorem catI_table1b (b c : B) :
    (TermLogic.CatI b c ↔ BooleanAlgebra.Conjoint b c) ∧
      (TermLogic.CatI b c ↔ ¬ Disjoint b c) ∧
      (TermLogic.CatI b c ↔ ¬ b ≤ cᶜ) ∧
      (TermLogic.CatI b c ↔ ¬ c ≤ bᶜ) ∧
      (TermLogic.CatI b c ↔ BooleanAlgebra.Exclusionary bᶜ cᶜ) ∧
      (TermLogic.CatI b c ↔ BooleanAlgebra.Conjoint c b) ∧
      (TermLogic.CatI b c ↔ BooleanAlgebra.Exclusionary cᶜ bᶜ) :=
  ⟨catI_iff_plain b c, catI_iff_complemented b c, catI_iff_obverse b c, catI_iff_reverse b c,
    catI_iff_inverse b c, catI_iff_converse b c, catI_iff_contrapositive b c⟩

/-! #### Row 2: `TermLogic.CatE b c` -/

/-- Plain single-symbol representation of `TermLogic.CatE b c`: `Disjoint b c`. -/
theorem catE_iff_plain (b c : B) : TermLogic.CatE b c ↔ Disjoint b c :=
  TermLogic.catE_iff_disjoint
/-- Complemented single-symbol representation of `TermLogic.CatE b c`:
`¬ BooleanAlgebra.Conjoint b c`. -/
theorem catE_iff_complemented (b c : B) :
    TermLogic.CatE b c ↔ ¬ BooleanAlgebra.Conjoint b c :=
  TermLogic.catE_iff_disjoint.trans BooleanAlgebra.not_conjoint_iff_disjoint.symm
/-- Obverse single-symbol representation of `TermLogic.CatE b c`: `b ≤ cᶜ`. -/
theorem catE_iff_obverse (b c : B) : TermLogic.CatE b c ↔ b ≤ cᶜ :=
  TermLogic.catE_iff_catA_compl.trans TermLogic.catA_iff_le
/-- Reverse single-symbol representation of `TermLogic.CatE b c`: `c ≤ bᶜ`. -/
theorem catE_iff_reverse (b c : B) : TermLogic.CatE b c ↔ c ≤ bᶜ :=
  TermLogic.catE_comm.trans (catE_iff_obverse c b)
/-- Inverse single-symbol representation of `TermLogic.CatE b c`:
`BooleanAlgebra.Exhaustive bᶜ cᶜ`. -/
theorem catE_iff_inverse (b c : B) :
    TermLogic.CatE b c ↔ BooleanAlgebra.Exhaustive bᶜ cᶜ :=
  TermLogic.catE_iff_disjoint.trans BooleanAlgebra.disjoint_iff_exhaustive_compl
/-- Converse single-symbol representation of `TermLogic.CatE b c`: `Disjoint c b`. -/
theorem catE_iff_converse (b c : B) : TermLogic.CatE b c ↔ Disjoint c b :=
  TermLogic.catE_comm.trans TermLogic.catE_iff_disjoint
/-- Contrapositive single-symbol representation of `TermLogic.CatE b c`:
`BooleanAlgebra.Exhaustive cᶜ bᶜ`. -/
theorem catE_iff_contrapositive (b c : B) :
    TermLogic.CatE b c ↔ BooleanAlgebra.Exhaustive cᶜ bᶜ :=
  TermLogic.catE_comm.trans (catE_iff_inverse c b)

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatE b c`. -/
theorem catE_table1b (b c : B) :
    (TermLogic.CatE b c ↔ Disjoint b c) ∧
      (TermLogic.CatE b c ↔ ¬ BooleanAlgebra.Conjoint b c) ∧
      (TermLogic.CatE b c ↔ b ≤ cᶜ) ∧
      (TermLogic.CatE b c ↔ c ≤ bᶜ) ∧
      (TermLogic.CatE b c ↔ BooleanAlgebra.Exhaustive bᶜ cᶜ) ∧
      (TermLogic.CatE b c ↔ Disjoint c b) ∧
      (TermLogic.CatE b c ↔ BooleanAlgebra.Exhaustive cᶜ bᶜ) :=
  ⟨catE_iff_plain b c, catE_iff_complemented b c, catE_iff_obverse b c, catE_iff_reverse b c,
    catE_iff_inverse b c, catE_iff_converse b c, catE_iff_contrapositive b c⟩

/-! #### Row 3: `TermLogic.CatO b c` -/

/-- Plain single-symbol representation of `TermLogic.CatO b c`: `¬ b ≤ c`. -/
theorem catO_iff_plain (b c : B) : TermLogic.CatO b c ↔ ¬ b ≤ c := TermLogic.catO_iff_not_le
/-- Complemented single-symbol representation of `TermLogic.CatO b c`: `¬ (b ≤ c)`. -/
theorem catO_iff_complemented (b c : B) : TermLogic.CatO b c ↔ ¬ (b ≤ c) :=
  TermLogic.catO_iff_not_le
/-- Obverse single-symbol representation of `TermLogic.CatO b c`:
`BooleanAlgebra.Conjoint b cᶜ`. -/
theorem catO_iff_obverse (b c : B) : TermLogic.CatO b c ↔ BooleanAlgebra.Conjoint b cᶜ :=
  Iff.rfl
/-- Reverse single-symbol representation of `TermLogic.CatO b c`:
`BooleanAlgebra.Exclusionary bᶜ c`. -/
theorem catO_iff_reverse (b c : B) : TermLogic.CatO b c ↔ BooleanAlgebra.Exclusionary bᶜ c := by
  rw [TermLogic.catO_def, ← BooleanAlgebra.conjoint_iff]
  simpa only [compl_compl] using BooleanAlgebra.conjoint_iff_exclusionary_compl (b := b) (c := cᶜ)
/-- Inverse single-symbol representation of `TermLogic.CatO b c`: `¬ cᶜ ≤ bᶜ`. -/
theorem catO_iff_inverse (b c : B) : TermLogic.CatO b c ↔ ¬ cᶜ ≤ bᶜ := by
  rw [TermLogic.catO_iff_not_le, compl_le_compl_iff_le]
/-- Converse single-symbol representation of `TermLogic.CatO b c`: `¬ b ≤ c`. -/
theorem catO_iff_converse (b c : B) : TermLogic.CatO b c ↔ ¬ b ≤ c := TermLogic.catO_iff_not_le
/-- Contrapositive single-symbol representation of `TermLogic.CatO b c`: `¬ cᶜ ≤ bᶜ`. -/
theorem catO_iff_contrapositive (b c : B) : TermLogic.CatO b c ↔ ¬ cᶜ ≤ bᶜ :=
  catO_iff_inverse b c

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatO b c`. -/
theorem catO_table1b (b c : B) :
    (TermLogic.CatO b c ↔ ¬ b ≤ c) ∧
      (TermLogic.CatO b c ↔ ¬ (b ≤ c)) ∧
      (TermLogic.CatO b c ↔ BooleanAlgebra.Conjoint b cᶜ) ∧
      (TermLogic.CatO b c ↔ BooleanAlgebra.Exclusionary bᶜ c) ∧
      (TermLogic.CatO b c ↔ ¬ cᶜ ≤ bᶜ) ∧
      (TermLogic.CatO b c ↔ ¬ b ≤ c) ∧
      (TermLogic.CatO b c ↔ ¬ cᶜ ≤ bᶜ) :=
  ⟨catO_iff_plain b c, catO_iff_complemented b c, catO_iff_obverse b c, catO_iff_reverse b c,
    catO_iff_inverse b c, catO_iff_converse b c, catO_iff_contrapositive b c⟩

/-! #### Row 4: `TermLogic.CatA b c` -/

/-- Plain single-symbol representation of `TermLogic.CatA b c`: `b ≤ c`. -/
theorem catA_iff_plain (b c : B) : TermLogic.CatA b c ↔ b ≤ c := TermLogic.catA_iff_le
/-- Complemented single-symbol representation of `TermLogic.CatA b c`: `¬ ¬ b ≤ c`. -/
theorem catA_iff_complemented (b c : B) : TermLogic.CatA b c ↔ ¬ ¬ b ≤ c :=
  TermLogic.catA_iff_le.trans not_not.symm
/-- Obverse single-symbol representation of `TermLogic.CatA b c`: `Disjoint b cᶜ`. -/
theorem catA_iff_obverse (b c : B) : TermLogic.CatA b c ↔ Disjoint b cᶜ := disjoint_iff.symm
/-- Reverse single-symbol representation of `TermLogic.CatA b c`:
`BooleanAlgebra.Exhaustive bᶜ c`. -/
theorem catA_iff_reverse (b c : B) : TermLogic.CatA b c ↔ BooleanAlgebra.Exhaustive bᶜ c := by
  rw [TermLogic.catA_def, ← disjoint_iff]
  simpa only [compl_compl] using BooleanAlgebra.disjoint_iff_exhaustive_compl (b := b) (c := cᶜ)
/-- Inverse single-symbol representation of `TermLogic.CatA b c`: `cᶜ ≤ bᶜ`. -/
theorem catA_iff_inverse (b c : B) : TermLogic.CatA b c ↔ cᶜ ≤ bᶜ := by
  rw [TermLogic.catA_iff_le, compl_le_compl_iff_le]
/-- Converse single-symbol representation of `TermLogic.CatA b c`: `b ≤ c`. -/
theorem catA_iff_converse (b c : B) : TermLogic.CatA b c ↔ b ≤ c := TermLogic.catA_iff_le
/-- Contrapositive single-symbol representation of `TermLogic.CatA b c`: `cᶜ ≤ bᶜ`. -/
theorem catA_iff_contrapositive (b c : B) : TermLogic.CatA b c ↔ cᶜ ≤ bᶜ :=
  catA_iff_inverse b c

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatA b c`. -/
theorem catA_table1b (b c : B) :
    (TermLogic.CatA b c ↔ b ≤ c) ∧
      (TermLogic.CatA b c ↔ ¬ ¬ b ≤ c) ∧
      (TermLogic.CatA b c ↔ Disjoint b cᶜ) ∧
      (TermLogic.CatA b c ↔ BooleanAlgebra.Exhaustive bᶜ c) ∧
      (TermLogic.CatA b c ↔ cᶜ ≤ bᶜ) ∧
      (TermLogic.CatA b c ↔ b ≤ c) ∧
      (TermLogic.CatA b c ↔ cᶜ ≤ bᶜ) :=
  ⟨catA_iff_plain b c, catA_iff_complemented b c, catA_iff_obverse b c, catA_iff_reverse b c,
    catA_iff_inverse b c, catA_iff_converse b c, catA_iff_contrapositive b c⟩

/-! #### Row 5: `TermLogic.CatOumlaut b c` -/

/-- Plain single-symbol representation of `TermLogic.CatOumlaut b c`: `¬ c ≤ b`. -/
theorem catOumlaut_iff_plain (b c : B) : TermLogic.CatOumlaut b c ↔ ¬ c ≤ b :=
  TermLogic.catOumlaut_iff_not_le
/-- Complemented single-symbol representation of `TermLogic.CatOumlaut b c`: `¬ (c ≤ b)`. -/
theorem catOumlaut_iff_complemented (b c : B) : TermLogic.CatOumlaut b c ↔ ¬ (c ≤ b) :=
  TermLogic.catOumlaut_iff_not_le
/-- Obverse single-symbol representation of `TermLogic.CatOumlaut b c`:
`BooleanAlgebra.Exclusionary b cᶜ`. -/
theorem catOumlaut_iff_obverse (b c : B) :
    TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Exclusionary b cᶜ :=
  (TermLogic.catO_iff_catOumlaut (b := c) (c := b)).symm.trans
    ((catO_iff_reverse c b).trans BooleanAlgebra.exclusionary_comm)
/-- Reverse single-symbol representation of `TermLogic.CatOumlaut b c`:
`BooleanAlgebra.Conjoint bᶜ c`. -/
theorem catOumlaut_iff_reverse (b c : B) :
    TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Conjoint bᶜ c :=
  Iff.rfl
/-- Inverse single-symbol representation of `TermLogic.CatOumlaut b c`: `¬ bᶜ ≤ cᶜ`. -/
theorem catOumlaut_iff_inverse (b c : B) : TermLogic.CatOumlaut b c ↔ ¬ bᶜ ≤ cᶜ :=
  (TermLogic.catO_iff_catOumlaut (b := c) (c := b)).symm.trans (catO_iff_inverse c b)
/-- Converse single-symbol representation of `TermLogic.CatOumlaut b c`: `¬ c ≤ b`. -/
theorem catOumlaut_iff_converse (b c : B) : TermLogic.CatOumlaut b c ↔ ¬ c ≤ b :=
  TermLogic.catOumlaut_iff_not_le
/-- Contrapositive single-symbol representation of `TermLogic.CatOumlaut b c`: `¬ bᶜ ≤ cᶜ`. -/
theorem catOumlaut_iff_contrapositive (b c : B) : TermLogic.CatOumlaut b c ↔ ¬ bᶜ ≤ cᶜ :=
  catOumlaut_iff_inverse b c

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatOumlaut b c`. -/
theorem catOumlaut_table1b (b c : B) :
    (TermLogic.CatOumlaut b c ↔ ¬ c ≤ b) ∧
      (TermLogic.CatOumlaut b c ↔ ¬ (c ≤ b)) ∧
      (TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Exclusionary b cᶜ) ∧
      (TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Conjoint bᶜ c) ∧
      (TermLogic.CatOumlaut b c ↔ ¬ bᶜ ≤ cᶜ) ∧
      (TermLogic.CatOumlaut b c ↔ ¬ c ≤ b) ∧
      (TermLogic.CatOumlaut b c ↔ ¬ bᶜ ≤ cᶜ) :=
  ⟨catOumlaut_iff_plain b c, catOumlaut_iff_complemented b c, catOumlaut_iff_obverse b c,
    catOumlaut_iff_reverse b c, catOumlaut_iff_inverse b c, catOumlaut_iff_converse b c,
    catOumlaut_iff_contrapositive b c⟩

/-! #### Row 6: `TermLogic.CatAumlaut b c` -/

/-- Plain single-symbol representation of `TermLogic.CatAumlaut b c`: `c ≤ b`. -/
theorem catAumlaut_iff_plain (b c : B) : TermLogic.CatAumlaut b c ↔ c ≤ b :=
  TermLogic.catAumlaut_iff_le
/-- Complemented single-symbol representation of `TermLogic.CatAumlaut b c`: `¬ ¬ c ≤ b`. -/
theorem catAumlaut_iff_complemented (b c : B) : TermLogic.CatAumlaut b c ↔ ¬ ¬ c ≤ b :=
  TermLogic.catAumlaut_iff_le.trans not_not.symm
/-- Obverse single-symbol representation of `TermLogic.CatAumlaut b c`:
`BooleanAlgebra.Exhaustive b cᶜ`. -/
theorem catAumlaut_iff_obverse (b c : B) :
    TermLogic.CatAumlaut b c ↔ BooleanAlgebra.Exhaustive b cᶜ :=
  (TermLogic.catA_iff_catAumlaut (b := c) (c := b)).symm.trans
    ((catA_iff_reverse c b).trans BooleanAlgebra.exhaustive_comm)
/-- Reverse single-symbol representation of `TermLogic.CatAumlaut b c`: `Disjoint bᶜ c`. -/
theorem catAumlaut_iff_reverse (b c : B) : TermLogic.CatAumlaut b c ↔ Disjoint bᶜ c :=
  (TermLogic.catA_iff_catAumlaut (b := c) (c := b)).symm.trans
    ((catA_iff_obverse c b).trans disjoint_comm)
/-- Inverse single-symbol representation of `TermLogic.CatAumlaut b c`: `bᶜ ≤ cᶜ`. -/
theorem catAumlaut_iff_inverse (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ≤ cᶜ :=
  (TermLogic.catA_iff_catAumlaut (b := c) (c := b)).symm.trans (catA_iff_inverse c b)
/-- Converse single-symbol representation of `TermLogic.CatAumlaut b c`: `c ≤ b`. -/
theorem catAumlaut_iff_converse (b c : B) : TermLogic.CatAumlaut b c ↔ c ≤ b :=
  TermLogic.catAumlaut_iff_le
/-- Contrapositive single-symbol representation of `TermLogic.CatAumlaut b c`: `bᶜ ≤ cᶜ`. -/
theorem catAumlaut_iff_contrapositive (b c : B) : TermLogic.CatAumlaut b c ↔ bᶜ ≤ cᶜ :=
  catAumlaut_iff_inverse b c

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatAumlaut b c`. -/
theorem catAumlaut_table1b (b c : B) :
    (TermLogic.CatAumlaut b c ↔ c ≤ b) ∧
      (TermLogic.CatAumlaut b c ↔ ¬ ¬ c ≤ b) ∧
      (TermLogic.CatAumlaut b c ↔ BooleanAlgebra.Exhaustive b cᶜ) ∧
      (TermLogic.CatAumlaut b c ↔ Disjoint bᶜ c) ∧
      (TermLogic.CatAumlaut b c ↔ bᶜ ≤ cᶜ) ∧
      (TermLogic.CatAumlaut b c ↔ c ≤ b) ∧
      (TermLogic.CatAumlaut b c ↔ bᶜ ≤ cᶜ) :=
  ⟨catAumlaut_iff_plain b c, catAumlaut_iff_complemented b c, catAumlaut_iff_obverse b c,
    catAumlaut_iff_reverse b c, catAumlaut_iff_inverse b c, catAumlaut_iff_converse b c,
    catAumlaut_iff_contrapositive b c⟩

/-! #### Row 7: `TermLogic.CatIumlaut b c` -/

/-- Plain single-symbol representation of `TermLogic.CatIumlaut b c`:
`BooleanAlgebra.Exclusionary b c`. -/
theorem catIumlaut_iff_plain (b c : B) :
    TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Exclusionary b c :=
  TermLogic.catIumlaut_iff_exclusionary
/-- Complemented single-symbol representation of `TermLogic.CatIumlaut b c`:
`¬ BooleanAlgebra.Exhaustive b c`. -/
theorem catIumlaut_iff_complemented (b c : B) :
    TermLogic.CatIumlaut b c ↔ ¬ BooleanAlgebra.Exhaustive b c :=
  TermLogic.catIumlaut_iff_exclusionary
/-- Obverse single-symbol representation of `TermLogic.CatIumlaut b c`: `¬ cᶜ ≤ b`. -/
theorem catIumlaut_iff_obverse (b c : B) : TermLogic.CatIumlaut b c ↔ ¬ cᶜ ≤ b := by
  rw [TermLogic.catIumlaut_def, ← TermLogic.catI_def]
  simpa only [compl_compl] using catI_iff_reverse bᶜ cᶜ
/-- Reverse single-symbol representation of `TermLogic.CatIumlaut b c`: `¬ bᶜ ≤ c`. -/
theorem catIumlaut_iff_reverse (b c : B) : TermLogic.CatIumlaut b c ↔ ¬ bᶜ ≤ c := by
  rw [TermLogic.catIumlaut_def, ← TermLogic.catI_def]
  simpa only [compl_compl] using catI_iff_obverse bᶜ cᶜ
/-- Inverse single-symbol representation of `TermLogic.CatIumlaut b c`:
`BooleanAlgebra.Conjoint bᶜ cᶜ`. -/
theorem catIumlaut_iff_inverse (b c : B) :
    TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Conjoint bᶜ cᶜ :=
  Iff.rfl
/-- Converse single-symbol representation of `TermLogic.CatIumlaut b c`:
`BooleanAlgebra.Exclusionary c b`. -/
theorem catIumlaut_iff_converse (b c : B) :
    TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Exclusionary c b :=
  TermLogic.catIumlaut_comm.trans TermLogic.catIumlaut_iff_exclusionary
/-- Contrapositive single-symbol representation of `TermLogic.CatIumlaut b c`:
`BooleanAlgebra.Conjoint cᶜ bᶜ`. -/
theorem catIumlaut_iff_contrapositive (b c : B) :
    TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Conjoint cᶜ bᶜ :=
  TermLogic.catIumlaut_comm

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatIumlaut b c`. -/
theorem catIumlaut_table1b (b c : B) :
    (TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Exclusionary b c) ∧
      (TermLogic.CatIumlaut b c ↔ ¬ BooleanAlgebra.Exhaustive b c) ∧
      (TermLogic.CatIumlaut b c ↔ ¬ cᶜ ≤ b) ∧
      (TermLogic.CatIumlaut b c ↔ ¬ bᶜ ≤ c) ∧
      (TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Conjoint bᶜ cᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Exclusionary c b) ∧
      (TermLogic.CatIumlaut b c ↔ BooleanAlgebra.Conjoint cᶜ bᶜ) :=
  ⟨catIumlaut_iff_plain b c, catIumlaut_iff_complemented b c, catIumlaut_iff_obverse b c,
    catIumlaut_iff_reverse b c, catIumlaut_iff_inverse b c, catIumlaut_iff_converse b c,
    catIumlaut_iff_contrapositive b c⟩

/-! #### Row 8: `TermLogic.CatEumlaut b c` -/

/-- Plain single-symbol representation of `TermLogic.CatEumlaut b c`:
`BooleanAlgebra.Exhaustive b c`. -/
theorem catEumlaut_iff_plain (b c : B) :
    TermLogic.CatEumlaut b c ↔ BooleanAlgebra.Exhaustive b c :=
  TermLogic.catEumlaut_iff_exhaustive
/-- Complemented single-symbol representation of `TermLogic.CatEumlaut b c`:
`¬ BooleanAlgebra.Exclusionary b c`. -/
theorem catEumlaut_iff_complemented (b c : B) :
    TermLogic.CatEumlaut b c ↔ ¬ BooleanAlgebra.Exclusionary b c :=
  TermLogic.catEumlaut_iff_exhaustive.trans BooleanAlgebra.not_exclusionary_iff_exhaustive.symm
/-- Obverse single-symbol representation of `TermLogic.CatEumlaut b c`: `cᶜ ≤ b`. -/
theorem catEumlaut_iff_obverse (b c : B) : TermLogic.CatEumlaut b c ↔ cᶜ ≤ b := by
  rw [TermLogic.catEumlaut_def, ← TermLogic.catE_def]
  simpa only [compl_compl] using catE_iff_reverse bᶜ cᶜ
/-- Reverse single-symbol representation of `TermLogic.CatEumlaut b c`: `bᶜ ≤ c`. -/
theorem catEumlaut_iff_reverse (b c : B) : TermLogic.CatEumlaut b c ↔ bᶜ ≤ c := by
  rw [TermLogic.catEumlaut_def, ← TermLogic.catE_def]
  simpa only [compl_compl] using catE_iff_obverse bᶜ cᶜ
/-- Inverse single-symbol representation of `TermLogic.CatEumlaut b c`: `Disjoint bᶜ cᶜ`. -/
theorem catEumlaut_iff_inverse (b c : B) : TermLogic.CatEumlaut b c ↔ Disjoint bᶜ cᶜ :=
  TermLogic.catEumlaut_iff_exhaustive.trans BooleanAlgebra.exhaustive_iff_disjoint_compl
/-- Converse single-symbol representation of `TermLogic.CatEumlaut b c`:
`BooleanAlgebra.Exhaustive c b`. -/
theorem catEumlaut_iff_converse (b c : B) :
    TermLogic.CatEumlaut b c ↔ BooleanAlgebra.Exhaustive c b :=
  TermLogic.catEumlaut_comm.trans TermLogic.catEumlaut_iff_exhaustive
/-- Contrapositive single-symbol representation of `TermLogic.CatEumlaut b c`: `Disjoint cᶜ bᶜ`. -/
theorem catEumlaut_iff_contrapositive (b c : B) :
    TermLogic.CatEumlaut b c ↔ Disjoint cᶜ bᶜ :=
  TermLogic.catEumlaut_comm.trans (catEumlaut_iff_inverse c b)

/-- Bundled 7-way single-symbol relational characterization of `TermLogic.CatEumlaut b c`. -/
theorem catEumlaut_table1b (b c : B) :
    (TermLogic.CatEumlaut b c ↔ BooleanAlgebra.Exhaustive b c) ∧
      (TermLogic.CatEumlaut b c ↔ ¬ BooleanAlgebra.Exclusionary b c) ∧
      (TermLogic.CatEumlaut b c ↔ cᶜ ≤ b) ∧
      (TermLogic.CatEumlaut b c ↔ bᶜ ≤ c) ∧
      (TermLogic.CatEumlaut b c ↔ Disjoint bᶜ cᶜ) ∧
      (TermLogic.CatEumlaut b c ↔ BooleanAlgebra.Exhaustive c b) ∧
      (TermLogic.CatEumlaut b c ↔ Disjoint cᶜ bᶜ) :=
  ⟨catEumlaut_iff_plain b c, catEumlaut_iff_complemented b c, catEumlaut_iff_obverse b c,
    catEumlaut_iff_reverse b c, catEumlaut_iff_inverse b c, catEumlaut_iff_converse b c,
    catEumlaut_iff_contrapositive b c⟩

/-- Converse-of-obverse (`cᶜ ? b`) and converse-of-reverse (`c ? bᶜ`) single-symbol
representations for all eight categorical relations. -/
theorem cat_converse_obverse_reverse (b c : B) :
    (TermLogic.CatI b c ↔ ¬ b ≤ cᶜ) ∧ (TermLogic.CatI b c ↔ ¬ c ≤ bᶜ) ∧
      (TermLogic.CatE b c ↔ b ≤ cᶜ) ∧ (TermLogic.CatE b c ↔ c ≤ bᶜ) ∧
      (TermLogic.CatO b c ↔ BooleanAlgebra.Conjoint cᶜ b) ∧
      (TermLogic.CatO b c ↔ BooleanAlgebra.Exclusionary c bᶜ) ∧
      (TermLogic.CatA b c ↔ Disjoint cᶜ b) ∧
      (TermLogic.CatA b c ↔ BooleanAlgebra.Exhaustive c bᶜ) ∧
      (TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Exclusionary cᶜ b) ∧
      (TermLogic.CatOumlaut b c ↔ BooleanAlgebra.Conjoint c bᶜ) ∧
      (TermLogic.CatAumlaut b c ↔ BooleanAlgebra.Exhaustive cᶜ b) ∧
      (TermLogic.CatAumlaut b c ↔ Disjoint c bᶜ) ∧
      (TermLogic.CatIumlaut b c ↔ ¬ cᶜ ≤ b) ∧ (TermLogic.CatIumlaut b c ↔ ¬ bᶜ ≤ c) ∧
      (TermLogic.CatEumlaut b c ↔ cᶜ ≤ b) ∧ (TermLogic.CatEumlaut b c ↔ bᶜ ≤ c) := by
  refine ⟨catI_iff_obverse b c, catI_iff_reverse b c, catE_iff_obverse b c, catE_iff_reverse b c,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, catIumlaut_iff_obverse b c, catIumlaut_iff_reverse b c,
    catEumlaut_iff_obverse b c, catEumlaut_iff_reverse b c⟩
  · exact (catO_iff_obverse b c).trans BooleanAlgebra.conjoint_comm
  · exact (catO_iff_reverse b c).trans BooleanAlgebra.exclusionary_comm
  · exact (catA_iff_obverse b c).trans disjoint_comm
  · exact (catA_iff_reverse b c).trans BooleanAlgebra.exhaustive_comm
  · exact (catOumlaut_iff_obverse b c).trans BooleanAlgebra.exclusionary_comm
  · exact (catOumlaut_iff_reverse b c).trans BooleanAlgebra.conjoint_comm
  · exact (catAumlaut_iff_obverse b c).trans BooleanAlgebra.exhaustive_comm
  · exact (catAumlaut_iff_reverse b c).trans disjoint_comm

end Table1b

section RelationConverse

/-- Relation-algebraic converse of `TermLogic.CatI`: `flip CatI = CatI`. -/
theorem flip_catI (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatI (B := B)) = TermLogic.CatI (B := B) := by
  ext b c; exact TermLogic.catI_comm

/-- Relation-algebraic converse of `TermLogic.CatE`: `flip CatE = CatE`. -/
theorem flip_catE (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatE (B := B)) = TermLogic.CatE (B := B) := by
  ext b c; exact TermLogic.catE_comm

/-- Relation-algebraic converse of `TermLogic.CatO`: `flip CatO = CatOumlaut`. -/
theorem flip_catO (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatO (B := B)) = TermLogic.CatOumlaut (B := B) := by
  ext b c; exact TermLogic.catO_iff_catOumlaut

/-- Relation-algebraic converse of `TermLogic.CatA`: `flip CatA = CatAumlaut`. -/
theorem flip_catA (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatA (B := B)) = TermLogic.CatAumlaut (B := B) := by
  ext b c; exact TermLogic.catA_iff_catAumlaut

/-- Relation-algebraic converse of `TermLogic.CatOumlaut`: `flip CatOumlaut = CatO`. -/
theorem flip_catOumlaut (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatOumlaut (B := B)) = TermLogic.CatO (B := B) := by
  ext b c; exact TermLogic.catO_iff_catOumlaut.symm

/-- Relation-algebraic converse of `TermLogic.CatAumlaut`: `flip CatAumlaut = CatA`. -/
theorem flip_catAumlaut (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatAumlaut (B := B)) = TermLogic.CatA (B := B) := by
  ext b c; exact TermLogic.catA_iff_catAumlaut.symm

/-- Relation-algebraic converse of `TermLogic.CatIumlaut`: `flip CatIumlaut = CatIumlaut`. -/
theorem flip_catIumlaut (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatIumlaut (B := B)) = TermLogic.CatIumlaut (B := B) := by
  ext b c; exact TermLogic.catIumlaut_comm

/-- Relation-algebraic converse of `TermLogic.CatEumlaut`: `flip CatEumlaut = CatEumlaut`. -/
theorem flip_catEumlaut (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatEumlaut (B := B)) = TermLogic.CatEumlaut (B := B) := by
  ext b c; exact TermLogic.catEumlaut_comm

/-- All eight relation-algebraic converse identities bundled together. -/
theorem cat_flip_laws (B : Type*) [BooleanAlgebra B] :
    flip (TermLogic.CatI (B := B)) = TermLogic.CatI (B := B) ∧
      flip (TermLogic.CatE (B := B)) = TermLogic.CatE (B := B) ∧
      flip (TermLogic.CatO (B := B)) = TermLogic.CatOumlaut (B := B) ∧
      flip (TermLogic.CatA (B := B)) = TermLogic.CatAumlaut (B := B) ∧
      flip (TermLogic.CatOumlaut (B := B)) = TermLogic.CatO (B := B) ∧
      flip (TermLogic.CatAumlaut (B := B)) = TermLogic.CatA (B := B) ∧
      flip (TermLogic.CatIumlaut (B := B)) = TermLogic.CatIumlaut (B := B) ∧
      flip (TermLogic.CatEumlaut (B := B)) = TermLogic.CatEumlaut (B := B) :=
  ⟨flip_catI B, flip_catE B, flip_catO B, flip_catA B,
    flip_catOumlaut B, flip_catAumlaut B, flip_catIumlaut B, flip_catEumlaut B⟩

/-- Power-set `Set α` specialization of single-symbol relational representations and relation
converses for `CatO`, `CatA`, `CatOumlaut`, `CatAumlaut`, `CatIumlaut`, and `CatEumlaut`. -/
theorem set_cat_single_symbol_iff {α : Type*} (s t : Set α) :
    (TermLogic.CatOumlaut s t ↔ ¬ t ⊆ s) ∧
      (TermLogic.CatAumlaut s t ↔ t ⊆ s) ∧
      (TermLogic.CatIumlaut s t ↔ s ∪ t ≠ Set.univ) ∧
      (TermLogic.CatEumlaut s t ↔ s ∪ t = Set.univ) ∧
      flip (TermLogic.CatI (B := Set α)) = TermLogic.CatI ∧
      flip (TermLogic.CatE (B := Set α)) = TermLogic.CatE ∧
      flip (TermLogic.CatO (B := Set α)) = TermLogic.CatOumlaut ∧
      flip (TermLogic.CatA (B := Set α)) = TermLogic.CatAumlaut :=
  ⟨TermLogic.catOumlaut_iff_not_le, TermLogic.catAumlaut_iff_le,
    TermLogic.catIumlaut_iff_exclusionary, TermLogic.catEumlaut_iff_exhaustive,
    flip_catI (Set α), flip_catE (Set α), flip_catO (Set α), flip_catA (Set α)⟩

/-- Power-set `Set α` specialization of single-symbol relational representations across all
eight categorical relations. -/
theorem set_cat_table1b {α : Type*} (s t : Set α) :
    (TermLogic.CatI s t ↔ BooleanAlgebra.Conjoint s t) ∧
      (TermLogic.CatE s t ↔ Disjoint s t) ∧
      (TermLogic.CatO s t ↔ ¬ s ⊆ t) ∧
      (TermLogic.CatA s t ↔ s ⊆ t) ∧
      (TermLogic.CatOumlaut s t ↔ ¬ t ⊆ s) ∧
      (TermLogic.CatAumlaut s t ↔ t ⊆ s) ∧
      (TermLogic.CatIumlaut s t ↔ BooleanAlgebra.Exclusionary s t) ∧
      (TermLogic.CatEumlaut s t ↔ BooleanAlgebra.Exhaustive s t) :=
  ⟨catI_iff_plain s t, catE_iff_plain s t, catO_iff_plain s t, catA_iff_plain s t,
    catOumlaut_iff_plain s t, catAumlaut_iff_plain s t,
    catIumlaut_iff_plain s t, catEumlaut_iff_plain s t⟩

end RelationConverse

/-! ### Complement-Free Sublattice Representations -/

section ComplementFreeSublattice

variable {B : Type*} [BooleanAlgebra B]

private lemma iff_and {P Q R : Prop} (h₁ : P ↔ Q) (h₂ : P ↔ R) : P ↔ Q ∧ R :=
  ⟨fun h ↦ ⟨h₁.mp h, h₂.mp h⟩, fun ⟨hq, _⟩ ↦ h₁.mpr hq⟩

/-- The six covering inclusions of the complement-free Hasse diagram
`⊥ ≤ b ⊓ c ≤ {b, c} ≤ b ⊔ c ≤ ⊤` in any Boolean algebra. -/
theorem sublattice_hasse_chain (b c : B) :
    ⊥ ≤ b ⊓ c ∧ b ⊓ c ≤ b ∧ b ⊓ c ≤ c ∧ b ≤ b ⊔ c ∧ c ≤ b ⊔ c ∧ b ⊔ c ≤ ⊤ :=
  ⟨bot_le, inf_le_left, inf_le_right, le_sup_left, le_sup_right, le_top⟩

/-- Transitive order relations in the complement-free sublattice generated by `b` and `c`. -/
theorem sublattice_transitive_orders (b c : B) :
    ⊥ ≤ b ∧ ⊥ ≤ c ∧ b ≤ ⊤ ∧ c ≤ ⊤ ∧ b ⊓ c ≤ b ⊔ c ∧ ⊥ ≤ b ⊔ c ∧ b ⊓ c ≤ ⊤ :=
  ⟨bot_le, bot_le, le_top, le_top, inf_le_sup, bot_le, le_top⟩

/-- Complement-free representation of `TermLogic.CatI b c`: `⊥ < b ⊓ c`. -/
theorem catI_table2 (b c : B) : TermLogic.CatI b c ↔ ⊥ < b ⊓ c :=
  TermLogic.catI_iff_bot_lt_inf

/-- Complement-free representations of `TermLogic.CatE b c`: `b ⊓ c = ⊥` and `b ⊓ c ≤ ⊥`. -/
theorem catE_table2 (b c : B) : TermLogic.CatE b c ↔ b ⊓ c = ⊥ ∧ b ⊓ c ≤ ⊥ :=
  iff_and (catE_iff_inf_eq_bot b c) (catE_iff_inf_le_bot b c)

/-- Complement-free meet and join representations of `TermLogic.CatO b c`:
`b ⊓ c < b` and `c < b ⊔ c`. -/
theorem catO_table2 (b c : B) : TermLogic.CatO b c ↔ b ⊓ c < b ∧ c < b ⊔ c :=
  iff_and TermLogic.catO_iff_inf_lt_left TermLogic.catO_iff_right_lt_sup

/-- Complement-free meet and join representations of `TermLogic.CatA b c`:
`(b ⊓ c = b ∧ b ≤ b ⊓ c) ∧ (b ⊔ c = c ∧ b ⊔ c ≤ c)`. -/
theorem catA_table2 (b c : B) :
    TermLogic.CatA b c ↔ (b ⊓ c = b ∧ b ≤ b ⊓ c) ∧ (b ⊔ c = c ∧ b ⊔ c ≤ c) :=
  iff_and (iff_and (catA_iff_inf_eq_subj b c) (catA_iff_subj_le_inf b c))
    (iff_and (catA_iff_sup_eq_pred b c) (catA_iff_sup_le_pred b c))

/-- Complement-free meet and join representations of `TermLogic.CatOumlaut b c`:
`b ⊓ c < c` and `b < b ⊔ c`. -/
theorem catOumlaut_table2 (b c : B) :
    TermLogic.CatOumlaut b c ↔ b ⊓ c < c ∧ b < b ⊔ c :=
  iff_and TermLogic.catOumlaut_iff_inf_lt_right TermLogic.catOumlaut_iff_left_lt_sup

/-- Complement-free meet and join representations of `TermLogic.CatAumlaut b c`:
`(b ⊓ c = c ∧ c ≤ b ⊓ c) ∧ (b ⊔ c = b ∧ b ⊔ c ≤ b)`. -/
theorem catAumlaut_table2 (b c : B) :
    TermLogic.CatAumlaut b c ↔ (b ⊓ c = c ∧ c ≤ b ⊓ c) ∧ (b ⊔ c = b ∧ b ⊔ c ≤ b) :=
  iff_and (iff_and (catAumlaut_iff_inf_eq_pred b c) (catAumlaut_iff_pred_le_inf b c))
    (iff_and (catAumlaut_iff_sup_eq_subj b c) (catAumlaut_iff_sup_le_subj b c))

/-- Complement-free representation of `TermLogic.CatIumlaut b c`: `b ⊔ c < ⊤`. -/
theorem catIumlaut_table2 (b c : B) : TermLogic.CatIumlaut b c ↔ b ⊔ c < ⊤ :=
  TermLogic.catIumlaut_iff_sup_lt_top

/-- Complement-free representations of `TermLogic.CatEumlaut b c`:
`b ⊔ c = ⊤` and `⊤ ≤ b ⊔ c`. -/
theorem catEumlaut_table2 (b c : B) :
    TermLogic.CatEumlaut b c ↔ b ⊔ c = ⊤ ∧ ⊤ ≤ b ⊔ c :=
  iff_and (catEumlaut_iff_sup_eq_top b c) (catEumlaut_iff_top_le_sup b c)

/-- Complement-free meet and join representations of all eight categorical relations across both
inclusion directions (`≤`/`<` and `≥`/`>`). -/
theorem cat_table2_representations (b c : B) :
    (TermLogic.CatI b c ↔ ⊥ < b ⊓ c) ∧
      (TermLogic.CatE b c ↔ b ⊓ c = ⊥ ∧ b ⊓ c ≤ ⊥) ∧
      (TermLogic.CatO b c ↔ b ⊓ c < b ∧ c < b ⊔ c) ∧
      (TermLogic.CatA b c ↔ (b ⊓ c = b ∧ b ≤ b ⊓ c) ∧ (b ⊔ c = c ∧ b ⊔ c ≤ c)) ∧
      (TermLogic.CatOumlaut b c ↔ b ⊓ c < c ∧ b < b ⊔ c) ∧
      (TermLogic.CatAumlaut b c ↔ (b ⊓ c = c ∧ c ≤ b ⊓ c) ∧ (b ⊔ c = b ∧ b ⊔ c ≤ b)) ∧
      (TermLogic.CatIumlaut b c ↔ b ⊔ c < ⊤) ∧
      (TermLogic.CatEumlaut b c ↔ b ⊔ c = ⊤ ∧ ⊤ ≤ b ⊔ c) :=
  ⟨catI_table2 b c, catE_table2 b c, catO_table2 b c, catA_table2 b c,
    catOumlaut_table2 b c, catAumlaut_table2 b c, catIumlaut_table2 b c, catEumlaut_table2 b c⟩

/-- Characterization of `b = ⊥`: `b = ⊥` if and only if both `TermLogic.CatA b c` and
`TermLogic.CatE b c` hold. -/
theorem eq_bot_iff_catA_and_catE (b c : B) :
    b = ⊥ ↔ TermLogic.CatA b c ∧ TermLogic.CatE b c := by
  rw [TermLogic.catA_iff_inf_eq_left, TermLogic.catE_def]
  exact ⟨fun hb ↦ ⟨by rw [hb, bot_inf_eq], by rw [hb, bot_inf_eq]⟩,
    fun ⟨hA, hE⟩ ↦ hA.symm.trans hE⟩

/-- Symbolic characterization of `b = ⊥`: `b = ⊥ ↔ b ≤ c ∧ Disjoint b c`. -/
theorem eq_bot_iff_le_and_disjoint (b c : B) : b = ⊥ ↔ b ≤ c ∧ Disjoint b c := by
  rw [← TermLogic.catA_iff_le, ← TermLogic.catE_iff_disjoint]
  exact eq_bot_iff_catA_and_catE b c

/-- Characterization of `b ≠ ⊥`: `b ≠ ⊥` if and only if `TermLogic.CatI b c` or
`TermLogic.CatO b c` holds. -/
theorem ne_bot_iff_catI_or_catO (b c : B) :
    b ≠ ⊥ ↔ TermLogic.CatI b c ∨ TermLogic.CatO b c := by
  rw [ne_eq, eq_bot_iff_catA_and_catE b c, not_and_or,
    ← TermLogic.catI_iff_not_catE, ← TermLogic.catO_iff_not_catA, or_comm]

/-- Symbolic characterization of `b ≠ ⊥`:
`b ≠ ⊥ ↔ BooleanAlgebra.Conjoint b c ∨ ¬ b ≤ c`. -/
theorem ne_bot_iff_conjoint_or_not_le (b c : B) :
    b ≠ ⊥ ↔ BooleanAlgebra.Conjoint b c ∨ ¬ b ≤ c := by
  rw [← TermLogic.catI_iff_conjoint, ← TermLogic.catO_iff_not_le]
  exact ne_bot_iff_catI_or_catO b c

/-- Power-set `Set α` specialization of the complement-free Hasse chain, complement-free
representations, and empty/nonempty subject characterizations. -/
theorem set_sublattice_and_table2 {α : Type*} (s t : Set α) :
    (∅ ⊆ s ∩ t ∧ s ∩ t ⊆ s ∧ s ∩ t ⊆ t ∧ s ⊆ s ∪ t ∧ t ⊆ s ∪ t ∧ s ∪ t ⊆ Set.univ) ∧
      ((TermLogic.CatI s t ↔ ∅ ⊂ s ∩ t) ∧
        (TermLogic.CatE s t ↔ s ∩ t = ∅ ∧ s ∩ t ⊆ ∅) ∧
        (TermLogic.CatO s t ↔ s ∩ t ⊂ s ∧ t ⊂ s ∪ t) ∧
        (TermLogic.CatA s t ↔ (s ∩ t = s ∧ s ⊆ s ∩ t) ∧ (s ∪ t = t ∧ s ∪ t ⊆ t)) ∧
        (TermLogic.CatOumlaut s t ↔ s ∩ t ⊂ t ∧ s ⊂ s ∪ t) ∧
        (TermLogic.CatAumlaut s t ↔ (s ∩ t = t ∧ t ⊆ s ∩ t) ∧ (s ∪ t = s ∧ s ∪ t ⊆ s)) ∧
        (TermLogic.CatIumlaut s t ↔ s ∪ t ⊂ Set.univ) ∧
        (TermLogic.CatEumlaut s t ↔ s ∪ t = Set.univ ∧ Set.univ ⊆ s ∪ t)) ∧
      (s = ∅ ↔ TermLogic.CatA s t ∧ TermLogic.CatE s t) ∧
      (s ≠ ∅ ↔ TermLogic.CatI s t ∨ TermLogic.CatO s t) :=
  ⟨sublattice_hasse_chain s t, cat_table2_representations s t,
    eq_bot_iff_catA_and_catE s t, ne_bot_iff_catI_or_catO s t⟩

end ComplementFreeSublattice

/-! ### Identity, Complementarity, Monovalent Collapse, Laws of Thought, and Logical Hexagon -/

section LawsAndHexagon

variable {B : Type*} [BooleanAlgebra B]

/-- Identity characterization via universal inclusion and its umlaut converse:
`b = c ↔ TermLogic.CatA b c ∧ TermLogic.CatAumlaut b c`. -/
theorem eq_iff_catA_and_catAumlaut' (b c : B) :
    b = c ↔ TermLogic.CatA b c ∧ TermLogic.CatAumlaut b c :=
  TermLogic.eq_iff_catA_and_catAumlaut

/-- Positive identity is equivalent to negative identity: `b = c ↔ bᶜ = cᶜ`. -/
theorem eq_iff_compl_eq_compl (b c : B) : b = c ↔ bᶜ = cᶜ :=
  compl_inj_iff.symm

/-- Complementarity characterization via universal negative and inverted universal negative
relations: `c = bᶜ ↔ TermLogic.CatE b c ∧ TermLogic.CatEumlaut b c`. -/
theorem compl_eq_iff_catE_and_catEumlaut (b c : B) :
    c = bᶜ ↔ TermLogic.CatE b c ∧ TermLogic.CatEumlaut b c := by
  rw [eq_comm, compl_eq_iff_isCompl, TermLogic.catE_iff_disjoint,
    TermLogic.catEumlaut_iff_exhaustive, BooleanAlgebra.exhaustive_iff]
  exact ⟨fun h ↦ ⟨h.disjoint, h.sup_eq_top⟩, fun ⟨hd, hs⟩ ↦ IsCompl.of_eq hd.eq_bot hs⟩

/-- Monovalent collapse: `b` and `c` are simultaneously equal and complementary
(`b = c ∧ c = bᶜ`) if and only if `(⊤ : B) = ⊥`. -/
theorem monovalent_collapse_iff (b c : B) : b = c ∧ c = bᶜ ↔ (⊤ : B) = ⊥ := by
  rw [← TermLogic.eq_and_eq_compl_iff_top_eq_bot (b := b) (c := c)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩⟩

/-- Positive identity law: `b ≤ b`. -/
theorem law_of_identity (b : B) : b ≤ b := le_rfl
/-- Negative identity law: `bᶜ ≤ bᶜ`. -/
theorem law_of_negative_identity (b : B) : bᶜ ≤ bᶜ := le_rfl
/-- Non-contradiction law (obverse form): `Disjoint b bᶜ`. -/
theorem law_of_noncontradiction (b : B) : Disjoint b bᶜ := disjoint_compl_right
/-- Non-contradiction law (reverse form): `Disjoint bᶜ b`. -/
theorem law_of_noncontradiction_symm (b : B) : Disjoint bᶜ b := disjoint_compl_left
/-- Excluded middle law (reverse form): `BooleanAlgebra.Exhaustive bᶜ b`. -/
theorem law_of_excluded_middle (b : B) : BooleanAlgebra.Exhaustive bᶜ b := compl_sup_eq_top
/-- Excluded middle law (obverse form): `BooleanAlgebra.Exhaustive b bᶜ`. -/
theorem law_of_excluded_middle_symm (b : B) : BooleanAlgebra.Exhaustive b bᶜ := sup_compl_eq_top
/-- Reflexive universal categorical relations: `TermLogic.CatA b b ∧ TermLogic.CatAumlaut b b`. -/
theorem catA_self_and_catAumlaut_self (b : B) :
    TermLogic.CatA b b ∧ TermLogic.CatAumlaut b b :=
  ⟨TermLogic.catA_iff_le.mpr le_rfl, TermLogic.catAumlaut_iff_le.mpr le_rfl⟩

/-- All eight variant forms of the laws of thought (positive identity, negative identity,
disjointness / non-contradiction in both orders, and exhaustion / excluded middle in both
orders). -/
theorem lawsOfThought (b : B) :
    (b ≤ b ∧ b ≤ b) ∧ (bᶜ ≤ bᶜ ∧ bᶜ ≤ bᶜ) ∧
      (Disjoint b bᶜ ∧ Disjoint bᶜ b) ∧
      (BooleanAlgebra.Exhaustive bᶜ b ∧ BooleanAlgebra.Exhaustive b bᶜ) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨disjoint_compl_right, disjoint_compl_left⟩,
    ⟨compl_sup_eq_top, sup_compl_eq_top⟩⟩

/-- All eight variant forms of the laws of thought are simultaneously equivalent to
`TermLogic.CatA b b ∧ TermLogic.CatAumlaut b b`. -/
theorem lawsOfThought_iff_catA_self_and_catAumlaut_self (b : B) :
    ((b ≤ b ∧ b ≤ b) ∧ (bᶜ ≤ bᶜ ∧ bᶜ ≤ bᶜ) ∧
      (Disjoint b bᶜ ∧ Disjoint bᶜ b) ∧
      (BooleanAlgebra.Exhaustive bᶜ b ∧ BooleanAlgebra.Exhaustive b bᶜ)) ↔
      (TermLogic.CatA b b ∧ TermLogic.CatAumlaut b b) :=
  ⟨fun _ ↦ catA_self_and_catAumlaut_self b, fun _ ↦ lawsOfThought b⟩

/-- Contradictory pairs of the logical hexagon of opposition without existential import:
`b ≠ ⊥ ↔ ¬ (b = ⊥)`, `CatO b c ↔ ¬ CatA b c`, and `CatI b c ↔ ¬ CatE b c`. -/
theorem logicalHexagon_contradictories (b c : B) :
    (b ≠ ⊥ ↔ ¬ (b = ⊥)) ∧
      (TermLogic.CatO b c ↔ ¬ TermLogic.CatA b c) ∧
      (TermLogic.CatI b c ↔ ¬ TermLogic.CatE b c) :=
  ⟨(ne_eq b ⊥).to_iff, TermLogic.catO_iff_not_catA, TermLogic.catI_iff_not_catE⟩

/-- Upward implication arrows of the logical hexagon of opposition without existential import:
`b = ⊥ → CatA b c`, `b = ⊥ → CatE b c`, `CatI b c → b ≠ ⊥`, and `CatO b c → b ≠ ⊥`. -/
theorem logicalHexagon_implications (b c : B) :
    (b = ⊥ → TermLogic.CatA b c) ∧
      (b = ⊥ → TermLogic.CatE b c) ∧
      (TermLogic.CatI b c → b ≠ ⊥) ∧
      (TermLogic.CatO b c → b ≠ ⊥) :=
  ⟨fun hb ↦ ((eq_bot_iff_catA_and_catE b c).mp hb).1,
    fun hb ↦ ((eq_bot_iff_catA_and_catE b c).mp hb).2,
    fun hI ↦ (ne_bot_iff_catI_or_catO b c).mpr (Or.inl hI),
    fun hO ↦ (ne_bot_iff_catI_or_catO b c).mpr (Or.inr hO)⟩

/-- Complete logical hexagon of opposition without existential import, combining the three
contradictory pairs, the four upward implication arrows, and the vertex characterizations of
`b = ⊥` and `b ≠ ⊥`. -/
theorem logicalHexagon (b c : B) :
    ((b ≠ ⊥ ↔ ¬ (b = ⊥)) ∧
      (TermLogic.CatO b c ↔ ¬ TermLogic.CatA b c) ∧
      (TermLogic.CatI b c ↔ ¬ TermLogic.CatE b c)) ∧
    ((b = ⊥ → TermLogic.CatA b c) ∧
      (b = ⊥ → TermLogic.CatE b c) ∧
      (TermLogic.CatI b c → b ≠ ⊥) ∧
      (TermLogic.CatO b c → b ≠ ⊥)) ∧
    ((b = ⊥ ↔ TermLogic.CatA b c ∧ TermLogic.CatE b c) ∧
      (b ≠ ⊥ ↔ TermLogic.CatI b c ∨ TermLogic.CatO b c)) :=
  ⟨logicalHexagon_contradictories b c, logicalHexagon_implications b c,
    ⟨eq_bot_iff_catA_and_catE b c, ne_bot_iff_catI_or_catO b c⟩⟩

/-- Symbolic formulation of the logical hexagon of opposition in terms of `b ≠ ⊥`, `b = ⊥`,
`BooleanAlgebra.Conjoint`, `Disjoint`, `b ≤ c`, and `¬ b ≤ c`. -/
theorem logicalHexagon_symbolic (b c : B) :
    ((b ≠ ⊥ ↔ ¬ (b = ⊥)) ∧
      (¬ b ≤ c ↔ ¬ (b ≤ c)) ∧
      (BooleanAlgebra.Conjoint b c ↔ ¬ Disjoint b c)) ∧
    ((b = ⊥ → b ≤ c) ∧
      (b = ⊥ → Disjoint b c) ∧
      (BooleanAlgebra.Conjoint b c → b ≠ ⊥) ∧
      (¬ b ≤ c → b ≠ ⊥)) ∧
    ((b = ⊥ ↔ b ≤ c ∧ Disjoint b c) ∧
      (b ≠ ⊥ ↔ BooleanAlgebra.Conjoint b c ∨ ¬ b ≤ c)) := by
  simpa only [TermLogic.catI_iff_conjoint, TermLogic.catE_iff_disjoint,
    TermLogic.catA_iff_le, TermLogic.catO_iff_not_le] using logicalHexagon b c

/-- Under subject existential import (`b ≠ ⊥`), the traditional square of opposition holds for
`CatA`, `CatE`, `CatI`, and `CatO`: contrariety of `A` and `E`, subalternations `A → I` and
`E → O`, and subcontrariety `I ∨ O`. -/
theorem square_of_opposition_of_ne_bot {b c : B} (hb : b ≠ ⊥) :
    ¬ (TermLogic.CatA b c ∧ TermLogic.CatE b c) ∧
      (TermLogic.CatA b c → TermLogic.CatI b c) ∧
      (TermLogic.CatE b c → TermLogic.CatO b c) ∧
      (TermLogic.CatI b c ∨ TermLogic.CatO b c) := by
  have hAE : ¬ (TermLogic.CatA b c ∧ TermLogic.CatE b c) := by
    rwa [← eq_bot_iff_catA_and_catE b c]
  refine ⟨hAE, ?_, ?_, (ne_bot_iff_catI_or_catO b c).mp hb⟩
  · intro hA
    exact TermLogic.catI_iff_not_catE.mpr fun hE ↦ hAE ⟨hA, hE⟩
  · intro hE
    exact TermLogic.catO_iff_not_catA.mpr fun hA ↦ hAE ⟨hA, hE⟩

/-- Counterexample showing that without subject existential import (`b ≠ ⊥`), `CatA b c ∧ CatE b c`
can hold simultaneously while neither `CatI b c` nor `CatO b c` holds (`b = ∅, c = ∅` in
`Set Unit`). -/
theorem not_square_of_opposition_without_existential_import :
    ∃ (b c : Set Unit),
      TermLogic.CatA b c ∧ TermLogic.CatE b c ∧ ¬ TermLogic.CatI b c ∧ ¬ TermLogic.CatO b c :=
  ⟨∅, ∅, by simp⟩

/-- Power-set `Set α` specialization of identity, complementarity, monovalent collapse, laws of
thought, and the logical hexagon of opposition without existential import. -/
theorem set_logicalHexagon {α : Type*} (s t : Set α) :
    (s = t ↔ TermLogic.CatA s t ∧ TermLogic.CatAumlaut s t) ∧
      (t = sᶜ ↔ TermLogic.CatE s t ∧ TermLogic.CatEumlaut s t) ∧
      ((s = t ∧ t = sᶜ) ↔ (Set.univ : Set α) = ∅) ∧
      ((s ⊆ s ∧ s ⊆ s) ∧ (sᶜ ⊆ sᶜ ∧ sᶜ ⊆ sᶜ) ∧
        (Disjoint s sᶜ ∧ Disjoint sᶜ s) ∧
        (BooleanAlgebra.Exhaustive sᶜ s ∧ BooleanAlgebra.Exhaustive s sᶜ)) ∧
      (((s ≠ ∅ ↔ ¬ (s = ∅)) ∧
        (¬ s ⊆ t ↔ ¬ (s ⊆ t)) ∧
        (BooleanAlgebra.Conjoint s t ↔ ¬ Disjoint s t)) ∧
      ((s = ∅ → s ⊆ t) ∧
        (s = ∅ → Disjoint s t) ∧
        (BooleanAlgebra.Conjoint s t → s ≠ ∅) ∧
        (¬ s ⊆ t → s ≠ ∅)) ∧
      ((s = ∅ ↔ s ⊆ t ∧ Disjoint s t) ∧
        (s ≠ ∅ ↔ BooleanAlgebra.Conjoint s t ∨ ¬ s ⊆ t))) :=
  ⟨eq_iff_catA_and_catAumlaut' s t, compl_eq_iff_catE_and_catEumlaut s t,
    monovalent_collapse_iff s t, lawsOfThought s, logicalHexagon_symbolic s t⟩

end LawsAndHexagon

end Papers.arxiv_2308_12973
