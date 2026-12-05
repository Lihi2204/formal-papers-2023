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

public import PaperLib.Logic.ProofTheory.TermLogic.McCollLadd

/-!
# Categorical Syllogisms, Axiom Independence, and Non-Derivability in the McColl–Ladd System

This module formalizes Section 7 ("McColl-Ladd (ML) system", Subsections 7.1–7.4 and Table 5) of
Antonielly Garcia Rodrigues and Eduardo Mario Dias, *"Proofs of valid categorical syllogisms in one
diagrammatic and two symbolic axiomatic systems"* (`arXiv:2308.12973v1`), in Lean with standard
axioms:

1. **Categorical representations (Section 7.1)**:
   - `mlA`, `mlE`, `mlI`, `mlO`, `mlStar` on `TermLogic.McCollLaddAlgebra` with `*_def` and
     `@[simp]` `*_iff` lemmas, `BooleanAlgebra.toMcCollLaddAlgebra` bridge lemmas, and `Set I`
     specializations (`set_mlA`, `set_mlE`, `set_mlI`, `set_mlO`, `set_mlStar`).
2. **Axioms ML1–ML5, Lemma ML6, subalternation, and Source Erratum #2 (Section 7.2)**:
   - Re-exported system axioms `ml1_iconversion`, `ml2_atransposition`, `ml3_etransposition`,
     `ml4_barbara1`, `ml5_darii1`, and derived Disamis-3 lemma `ml6_disamis_3`.
   - Unconditional failure of subalternation without existential import
     (`ml_subaltern_AI_counterexample`, `not_ml_subaltern_AI`, `ml_subaltern_EO_counterexample`,
     `not_ml_subaltern_EO`), conditional subalternation under inhabited subject (`ml_subaltern_AI`,
     `ml_subaltern_EO`), and refutation of the converse subalternation equivalences
     (`ml_subaltern_AI_converse_counterexample`, `not_ml_subaltern_AI_converse`,
     `ml_subaltern_EO_converse_counterexample`, `not_ml_subaltern_EO_converse`).
3. **All 24 classic categorical syllogisms in ML (Section 7.3)**:
   - Complete proofs of all 24 moods `ml_barbara_1` through `ml_calemos_4` (including both `C1`
     and `C2` conclusions for the five subalternated moods `Barbari-1`, `Celaront-1`,
     `Camestros-2`, `Cesaro-2`, `Calemos-4`) and their `Set I` specializations `set_ml_barbara_1`
     through `set_ml_calemos_4`.
4. **Minimal-axiom matrix, axiom independence, and unprovable principles (Section 7.4, Table 5)**:
   - Algebraic typeclasses `SubConjAlgebra`, `RelTermAlgebra`, `TransSubAlgebra`,
     `DariiConjointAlgebra`, `SymmConjointAlgebra`, `ETransSubAlgebra`, and `ATransSubAlgebra`,
     together with minimal-axiom proofs `mlMin_barbara_1` through `mlMin_calemos_4` matching
     every checkmark of Table 5 (`tab:ML_matrix`).
   - Mutual independence of ML1–ML5 (`ml1_independent` through `ml5_independent`) via explicit
     finite countermodels on `Bool`, `Fin 3`, and `Fin 5`.
   - Non-derivability in `TermLogic.McCollLaddAlgebra` of the principles listed in Section
     7.4(a)–(h): empty/bottom/universal terms, reflexivity and antisymmetry of inclusion,
     bridge laws between inclusion and conjointness, left and right term inhabitation,
     complementation involution, and the four laws of thought (positive identity, negative
     identity, non-contradiction, and excluded third).

## Main declarations

- `Papers.arxiv_2308_12973.mlA`, `mlE`, `mlI`, `mlO`, `mlStar`, `set_mlA`, `set_mlE`, `set_mlI`,
  `set_mlO`, `set_mlStar`.
- `Papers.arxiv_2308_12973.ml1_iconversion`, `ml2_atransposition`, `ml3_etransposition`,
  `ml4_barbara1`, `ml5_darii1`, `ml6_disamis_3`, `ml_subaltern_AI`, `ml_subaltern_EO`,
  `not_ml_subaltern_AI`, `not_ml_subaltern_EO`, `not_ml_subaltern_AI_converse`,
  `not_ml_subaltern_EO_converse`.
- `Papers.arxiv_2308_12973.ml_barbara_1` .. `ml_calemos_4`,
  `Papers.arxiv_2308_12973.set_ml_barbara_1` .. `set_ml_calemos_4`.
- `Papers.arxiv_2308_12973.SubConjAlgebra`, `RelTermAlgebra`, `TransSubAlgebra`,
  `DariiConjointAlgebra`, `SymmConjointAlgebra`, `ETransSubAlgebra`, `ATransSubAlgebra`,
  `Papers.arxiv_2308_12973.mlMin_barbara_1` .. `mlMin_calemos_4`.
- `Papers.arxiv_2308_12973.ml1_independent` .. `ml5_independent`,
  `Papers.arxiv_2308_12973.ml_not_provable_empty_term`,
  `Papers.arxiv_2308_12973.ml_not_provable_sub_refl`,
  `Papers.arxiv_2308_12973.ml_not_provable_sub_antisymm`,
  `Papers.arxiv_2308_12973.ml_not_provable_sub_iff_not_conj_compl`,
  `Papers.arxiv_2308_12973.ml_not_provable_conj_iff_not_sub_compl`,
  `Papers.arxiv_2308_12973.ml_not_provable_conj_self_left`,
  `Papers.arxiv_2308_12973.ml_not_provable_conj_self_right`,
  `Papers.arxiv_2308_12973.ml_not_provable_involution`,
  `Papers.arxiv_2308_12973.ml_not_provable_positive_identity`,
  `Papers.arxiv_2308_12973.ml_not_provable_negative_identity`,
  `Papers.arxiv_2308_12973.ml_not_provable_non_contradiction`,
  `Papers.arxiv_2308_12973.ml_not_provable_excluded_third`.

## Source correspondence

- `arXiv:2308.12973v1`, Section 7.1: categorical forms `A`, `E`, `I`, `O`, `*` in ML.
- `arXiv:2308.12973v1`, Section 7.2: axioms `(ML1)`–`(ML5)`, lemma `(ML6)`, and conditional
  subalternation.
- `arXiv:2308.12973v1`, Section 7.3: proofs of all 24 categorical syllogisms in ML.
- `arXiv:2308.12973v1`, Section 7.4 and Table 5: minimal axiom dependencies per syllogism and
  unprovable logical principles `(a)`–`(h)`.

## Formalization Notes

- In `arXiv:2308.12973v1`, Section 7.2, the conditional subalternation laws are written using the
  bidirectional derivation symbol (`b ⋓ b, b ⊆ c ⫤⊩ b ⋓ c` and `b ⋓ b, b ⊆ c' ⫤⊩ b ⋓ c'`).
  While the forward entailments hold by `(ML5)`, both converse entailments fail in `Set Bool`:
  taking `b = Set.univ` and `c = {true}` gives `mlI b c` without `mlA b c`
  (`ml_subaltern_AI_converse_counterexample`), and taking `b = Set.univ` and `c = {false}` gives
  `mlO b c` without `mlE b c` (`ml_subaltern_EO_converse_counterexample`). The valid laws are the
  one-directional implications `ml_subaltern_AI` and `ml_subaltern_EO`.
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.BooleanAlgebra.Conjoint` in the root namespace. -/
abbrev _root_.BooleanAlgebra.Conjoint {B : Type*} [BooleanAlgebra B] (b c : B) : Prop :=
  PaperLib.BooleanAlgebra.Conjoint b c

namespace Papers.arxiv_2308_12973

open PaperLib
open TermLogic

/-! ### Section 7.1: McColl–Ladd Categorical Representations -/

section CategoricalForms

variable {α : Type*}

/-- Universal affirmative categorical proposition `A(b, c)` in a `McCollLaddAlgebra`:
every `b` is `c`, represented as `sub b c`. -/
def mlA [McCollLaddAlgebra α] (b c : α) : Prop :=
  McCollLaddAlgebra.sub b c

/-- Universal negative categorical proposition `E(b, c)` in a `McCollLaddAlgebra`:
no `b` is `c`, represented as `sub b (compl c)`. -/
def mlE [McCollLaddAlgebra α] (b c : α) : Prop :=
  McCollLaddAlgebra.sub b (McCollLaddAlgebra.compl c)

/-- Particular affirmative categorical proposition `I(b, c)` in a `McCollLaddAlgebra`:
at least one `b` is `c`, represented as `conj b c`. -/
def mlI [McCollLaddAlgebra α] (b c : α) : Prop :=
  McCollLaddAlgebra.conj b c

/-- Particular negative categorical proposition `O(b, c)` in a `McCollLaddAlgebra`:
at least one `b` is not `c`, represented as `conj b (compl c)`. -/
def mlO [McCollLaddAlgebra α] (b c : α) : Prop :=
  McCollLaddAlgebra.conj b (McCollLaddAlgebra.compl c)

/-- Existential import (inhabitation) assertion `*(b)` in a `McCollLaddAlgebra`:
at least one `b` exists, represented as `conj b b`. -/
def mlStar [McCollLaddAlgebra α] (b : α) : Prop :=
  McCollLaddAlgebra.conj b b

/-- Definitional expansion of `mlA`. -/
lemma mlA_def [McCollLaddAlgebra α] (b c : α) :
    mlA b c = McCollLaddAlgebra.sub b c := rfl

/-- Definitional expansion of `mlE`. -/
lemma mlE_def [McCollLaddAlgebra α] (b c : α) :
    mlE b c = McCollLaddAlgebra.sub b (McCollLaddAlgebra.compl c) := rfl

/-- Definitional expansion of `mlI`. -/
lemma mlI_def [McCollLaddAlgebra α] (b c : α) :
    mlI b c = McCollLaddAlgebra.conj b c := rfl

/-- Definitional expansion of `mlO`. -/
lemma mlO_def [McCollLaddAlgebra α] (b c : α) :
    mlO b c = McCollLaddAlgebra.conj b (McCollLaddAlgebra.compl c) := rfl

/-- Definitional expansion of `mlStar`. -/
lemma mlStar_def [McCollLaddAlgebra α] (b : α) :
    mlStar b = McCollLaddAlgebra.conj b b := rfl

/-- Relational characterization of `mlA`. -/
@[simp]
theorem mlA_iff [McCollLaddAlgebra α] (b c : α) :
    mlA b c ↔ McCollLaddAlgebra.sub b c := Iff.rfl

/-- Relational characterization of `mlE`. -/
@[simp]
theorem mlE_iff [McCollLaddAlgebra α] (b c : α) :
    mlE b c ↔ McCollLaddAlgebra.sub b (McCollLaddAlgebra.compl c) := Iff.rfl

/-- Relational characterization of `mlI`. -/
@[simp]
theorem mlI_iff [McCollLaddAlgebra α] (b c : α) :
    mlI b c ↔ McCollLaddAlgebra.conj b c := Iff.rfl

/-- Relational characterization of `mlO`. -/
@[simp]
theorem mlO_iff [McCollLaddAlgebra α] (b c : α) :
    mlO b c ↔ McCollLaddAlgebra.conj b (McCollLaddAlgebra.compl c) := Iff.rfl

/-- Relational characterization of `mlStar`. -/
@[simp]
theorem mlStar_iff [McCollLaddAlgebra α] (b : α) :
    mlStar b ↔ McCollLaddAlgebra.conj b b := Iff.rfl

/-- On any `BooleanAlgebra B`, `mlA` under `BooleanAlgebra.toMcCollLaddAlgebra` coincides with
lattice order `b ≤ c`. -/
theorem boolean_mlA_iff {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlA B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ b ≤ c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub b c

/-- On any `BooleanAlgebra B`, `mlE` under `BooleanAlgebra.toMcCollLaddAlgebra` coincides with
`b ≤ cᶜ`. -/
theorem boolean_mlE_iff {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlE B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ b ≤ cᶜ := by
  rw [@mlE_iff B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra,
    TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub,
    TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_compl]

/-- On any `BooleanAlgebra B`, `mlI` under `BooleanAlgebra.toMcCollLaddAlgebra` coincides with
`BooleanAlgebra.Conjoint b c`. -/
theorem boolean_mlI_iff {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlI B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔
      _root_.BooleanAlgebra.Conjoint b c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj b c

/-- On any `BooleanAlgebra B`, `mlO` under `BooleanAlgebra.toMcCollLaddAlgebra` coincides with
`BooleanAlgebra.Conjoint b cᶜ`. -/
theorem boolean_mlO_iff {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlO B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔
      _root_.BooleanAlgebra.Conjoint b cᶜ := by
  rw [@mlO_iff B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra,
    TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj,
    TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_compl]

/-- On any `BooleanAlgebra B`, `mlStar` under `BooleanAlgebra.toMcCollLaddAlgebra` coincides with
`b ≠ ⊥`. -/
theorem boolean_mlStar_iff {B : Type*} [BooleanAlgebra B] (b : B) :
    @mlStar B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b ↔ b ≠ ⊥ := by
  rw [@mlStar_iff B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra,
    TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj,
    PaperLib.BooleanAlgebra.conjoint_iff, inf_idem]

/-- On any `BooleanAlgebra B`, `mlA` under `BooleanAlgebra.toMcCollLaddAlgebra` agrees with
`TermLogic.CatA`. -/
theorem boolean_mlA_iff_catA {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlA B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ TermLogic.CatA b c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub_iff_catA b c

/-- On any `BooleanAlgebra B`, `mlE` under `BooleanAlgebra.toMcCollLaddAlgebra` agrees with
`TermLogic.CatE`. -/
theorem boolean_mlE_iff_catE {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlE B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ TermLogic.CatE b c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_sub_compl_iff_catE b c

/-- On any `BooleanAlgebra B`, `mlI` under `BooleanAlgebra.toMcCollLaddAlgebra` agrees with
`TermLogic.CatI`. -/
theorem boolean_mlI_iff_catI {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlI B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ TermLogic.CatI b c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_iff_catI b c

/-- On any `BooleanAlgebra B`, `mlO` under `BooleanAlgebra.toMcCollLaddAlgebra` agrees with
`TermLogic.CatO`. -/
theorem boolean_mlO_iff_catO {B : Type*} [BooleanAlgebra B] (b c : B) :
    @mlO B TermLogic.BooleanAlgebra.toMcCollLaddAlgebra b c ↔ TermLogic.CatO b c :=
  TermLogic.BooleanAlgebra.toMcCollLaddAlgebra_conj_compl_iff_catO b c

/-- In `Set I`, `mlA b c` holds if and only if `b ⊆ c`. -/
theorem set_mlA {I : Type*} (b c : Set I) : mlA b c ↔ b ⊆ c :=
  TermLogic.Set.mcCollLadd_sub b c

/-- In `Set I`, `mlE b c` holds if and only if `Disjoint b c`. -/
theorem set_mlE {I : Type*} (b c : Set I) : mlE b c ↔ Disjoint b c :=
  TermLogic.Set.mcCollLadd_sub_compl_iff b c

/-- In `Set I`, `mlI b c` holds if and only if `(b ∩ c).Nonempty`. -/
theorem set_mlI {I : Type*} (b c : Set I) : mlI b c ↔ (b ∩ c).Nonempty :=
  TermLogic.Set.mcCollLadd_conj b c

/-- In `Set I`, `mlO b c` holds if and only if `(b \ c).Nonempty`. -/
theorem set_mlO {I : Type*} (b c : Set I) : mlO b c ↔ (b \ c).Nonempty :=
  TermLogic.Set.mcCollLadd_conj_compl_iff b c

/-- In `Set I`, `mlStar b` holds if and only if `b.Nonempty`. -/
theorem set_mlStar {I : Type*} (b : Set I) : mlStar b ↔ b.Nonempty := by
  rw [mlStar_iff, TermLogic.Set.mcCollLadd_conj, _root_.Set.inter_self]

end CategoricalForms

/-! ### Section 7.2: System Axioms ML1–ML5, Lemma ML6, and Subalternation -/

section AxiomsAndSubalternation

variable {α : Type*} [McCollLaddAlgebra α]

/-- Axiom **(ML1)** (I-conversion): `mlI b c ↔ mlI c b`. -/
theorem ml1_iconversion (b c : α) : mlI b c ↔ mlI c b :=
  McCollLaddAlgebra.conj_comm b c

/-- Axiom **(ML2)** (A-transposition): `mlA b c ↔ mlA (compl c) (compl b)`. -/
theorem ml2_atransposition (b c : α) :
    mlA b c ↔ mlA (McCollLaddAlgebra.compl c) (McCollLaddAlgebra.compl b) :=
  McCollLaddAlgebra.sub_iff_compl b c

/-- Axiom **(ML3)** (E-transposition): `mlE b c ↔ mlE c b`. -/
theorem ml3_etransposition (b c : α) : mlE b c ↔ mlE c b :=
  McCollLaddAlgebra.sub_compl_iff b c

/-- Axiom **(ML4)** (Barbara-1): if `mlA b c` and `mlA c d`, then `mlA b d`. -/
theorem ml4_barbara1 {b c d : α} (hbc : mlA b c) (hcd : mlA c d) : mlA b d :=
  McCollLaddAlgebra.sub_trans hbc hcd

/-- Axiom **(ML5)** (Darii-1): if `mlI b c` and `mlA c d`, then `mlI b d`. -/
theorem ml5_darii1 {b c d : α} (hbc : mlI b c) (hcd : mlA c d) : mlI b d :=
  McCollLaddAlgebra.conj_of_conj_of_sub hbc hcd

/-- Derived lemma **(ML6)** (Disamis-3): if `mlI c b` and `mlA c d`, then `mlI d b`. -/
theorem ml6_disamis_3 {b c d : α} (hcb : mlI c b) (hcd : mlA c d) : mlI d b :=
  McCollLaddAlgebra.conj_of_sub_of_conj hcb hcd

/-- Conditional affirmative subalternation under inhabited subject:
if `mlStar b` and `mlA b c`, then `mlI b c`. -/
theorem ml_subaltern_AI {b c : α} (hb : mlStar b) (hbc : mlA b c) : mlI b c :=
  McCollLaddAlgebra.conj_of_self_of_sub hb hbc

/-- Conditional negative subalternation under inhabited subject:
if `mlStar b` and `mlE b c`, then `mlO b c`. -/
theorem ml_subaltern_EO {b c : α} (hb : mlStar b) (hbc : mlE b c) : mlO b c :=
  McCollLaddAlgebra.conj_compl_of_self_of_sub_compl hb hbc

/-- Counterexample in `Set Bool` (at `b = ∅, c = ∅`) showing that unconditional subalternation
`mlA b c → mlI b c` fails when existential import is absent. -/
theorem ml_subaltern_AI_counterexample :
    ∃ b c : Set Bool, mlA b c ∧ ¬ mlI b c := by
  refine ⟨∅, ∅, ?_, ?_⟩ <;> simp

/-- In general `McCollLaddAlgebra`s, `mlA b c` does not entail `mlI b c`. -/
theorem not_ml_subaltern_AI :
    ¬ ∀ (β : Type) [McCollLaddAlgebra β] (b c : β), mlA b c → mlI b c := by
  intro h
  obtain ⟨b, c, hbc, hnot⟩ := ml_subaltern_AI_counterexample
  exact hnot (h (Set Bool) b c hbc)

/-- Counterexample in `Set Bool` (at `b = ∅, c = ∅`) showing that unconditional subalternation
`mlE b c → mlO b c` fails when existential import is absent. -/
theorem ml_subaltern_EO_counterexample :
    ∃ b c : Set Bool, mlE b c ∧ ¬ mlO b c := by
  refine ⟨∅, ∅, ?_, ?_⟩ <;> simp

/-- In general `McCollLaddAlgebra`s, `mlE b c` does not entail `mlO b c`. -/
theorem not_ml_subaltern_EO :
    ¬ ∀ (β : Type) [McCollLaddAlgebra β] (b c : β), mlE b c → mlO b c := by
  intro h
  obtain ⟨b, c, hbc, hnot⟩ := ml_subaltern_EO_counterexample
  exact hnot (h (Set Bool) b c hbc)

/-- Counterexample in `Set Bool` (at `b = Set.univ`, `c = {true}`) refuting the converse
affirmative subalternation schema `mlI b c → mlStar b ∧ mlA b c`. -/
theorem ml_subaltern_AI_converse_counterexample :
    ∃ b c : Set Bool, mlI b c ∧ ¬ (mlStar b ∧ mlA b c) := by
  refine ⟨_root_.Set.univ, {true}, ?_, ?_⟩
  · simp
  · rintro ⟨_, hsub⟩
    have hmem : false ∈ ({true} : Set Bool) := hsub (by simp)
    simp at hmem

/-- In general `McCollLaddAlgebra`s, `mlI b c` does not entail `mlStar b ∧ mlA b c`. -/
theorem not_ml_subaltern_AI_converse :
    ¬ ∀ (β : Type) [McCollLaddAlgebra β] (b c : β), mlI b c → mlStar b ∧ mlA b c := by
  intro h
  obtain ⟨b, c, hbc, hnot⟩ := ml_subaltern_AI_converse_counterexample
  exact hnot (h (Set Bool) b c hbc)

/-- Counterexample in `Set Bool` (at `b = Set.univ`, `c = {false}`) refuting the converse
negative subalternation schema `mlO b c → mlStar b ∧ mlE b c`. -/
theorem ml_subaltern_EO_converse_counterexample :
    ∃ b c : Set Bool, mlO b c ∧ ¬ (mlStar b ∧ mlE b c) := by
  refine ⟨_root_.Set.univ, {false}, ?_, ?_⟩
  · simp
  · rintro ⟨_, hsub⟩
    have hmem : false ∈ ({false} : Set Bool)ᶜ := hsub (by simp)
    simp at hmem

/-- In general `McCollLaddAlgebra`s, `mlO b c` does not entail `mlStar b ∧ mlE b c`. -/
theorem not_ml_subaltern_EO_converse :
    ¬ ∀ (β : Type) [McCollLaddAlgebra β] (b c : β), mlO b c → mlStar b ∧ mlE b c := by
  intro h
  obtain ⟨b, c, hbc, hnot⟩ := ml_subaltern_EO_converse_counterexample
  exact hnot (h (Set Bool) b c hbc)

end AxiomsAndSubalternation

/-! ### Section 7.3: All 24 Classic Categorical Syllogisms in ML -/

section MLSyllogisms

variable {α : Type*} [McCollLaddAlgebra α]

/-- **Barbara-1** in ML: `mlA s m → mlA m p → mlA s p`. -/
theorem ml_barbara_1 {s m p : α} (hsm : mlA s m) (hmp : mlA m p) : mlA s p :=
  McCollLaddAlgebra.sub_trans hsm hmp

/-- **Barbari-1** in ML: `mlA s m → mlA m p → mlStar s → mlA s p ∧ mlI s p`. -/
theorem ml_barbari_1 {s m p : α} (hsm : mlA s m) (hmp : mlA m p) (hs : mlStar s) :
    mlA s p ∧ mlI s p :=
  ⟨ml_barbara_1 hsm hmp, ml_subaltern_AI hs (ml_barbara_1 hsm hmp)⟩

/-- **Celarent-1** in ML: `mlA s m → mlE m p → mlE s p`. -/
theorem ml_celarent_1 {s m p : α} (hsm : mlA s m) (hmp : mlE m p) : mlE s p :=
  McCollLaddAlgebra.sub_compl_of_sub hsm hmp

/-- **Celaront-1** in ML: `mlA s m → mlE m p → mlStar s → mlE s p ∧ mlO s p`. -/
theorem ml_celaront_1 {s m p : α} (hsm : mlA s m) (hmp : mlE m p) (hs : mlStar s) :
    mlE s p ∧ mlO s p :=
  ⟨ml_celarent_1 hsm hmp, ml_subaltern_EO hs (ml_celarent_1 hsm hmp)⟩

/-- **Camestres-2** in ML: `mlE s m → mlA p m → mlE s p`. -/
theorem ml_camestres_2 {s m p : α} (hsm : mlE s m) (hpm : mlA p m) : mlE s p :=
  McCollLaddAlgebra.sub_trans hsm ((McCollLaddAlgebra.sub_iff_compl p m).mp hpm)

/-- **Camestros-2** in ML: `mlE s m → mlA p m → mlStar s → mlE s p ∧ mlO s p`. -/
theorem ml_camestros_2 {s m p : α} (hsm : mlE s m) (hpm : mlA p m) (hs : mlStar s) :
    mlE s p ∧ mlO s p :=
  ⟨ml_camestres_2 hsm hpm, ml_subaltern_EO hs (ml_camestres_2 hsm hpm)⟩

/-- **Bamalip-4** in ML: `mlA m s → mlA p m → mlStar p → mlI s p`. -/
theorem ml_bamalip_4 {s m p : α} (hms : mlA m s) (hpm : mlA p m) (hp : mlStar p) :
    mlI s p :=
  ml6_disamis_3 hp (ml_barbara_1 hpm hms)

/-- **Darapti-3** in ML: `mlA m s → mlA m p → mlStar m → mlI s p`. -/
theorem ml_darapti_3 {s m p : α} (hms : mlA m s) (hmp : mlA m p) (hm : mlStar m) :
    mlI s p :=
  McCollLaddAlgebra.conj_of_self_of_sub_of_sub hm hms hmp

/-- **Felapton-3** in ML: `mlA m s → mlE m p → mlStar m → mlO s p`. -/
theorem ml_felapton_3 {s m p : α} (hms : mlA m s) (hmp : mlE m p) (hm : mlStar m) :
    mlO s p :=
  McCollLaddAlgebra.conj_compl_of_self_of_sub_of_sub_compl hm hms hmp

/-- **Disamis-3** in ML: `mlA m s → mlI m p → mlI s p`. -/
theorem ml_disamis_3 {s m p : α} (hms : mlA m s) (hmp : mlI m p) : mlI s p :=
  McCollLaddAlgebra.conj_of_sub_of_conj hmp hms

/-- **Bokardo-3** in ML: `mlA m s → mlO m p → mlO s p`. -/
theorem ml_bokardo_3 {s m p : α} (hms : mlA m s) (hmp : mlO m p) : mlO s p :=
  McCollLaddAlgebra.conj_of_sub_of_conj hmp hms

/-- **Darii-1** in ML: `mlI s m → mlA m p → mlI s p`. -/
theorem ml_darii_1 {s m p : α} (hsm : mlI s m) (hmp : mlA m p) : mlI s p :=
  McCollLaddAlgebra.conj_of_conj_of_sub hsm hmp

/-- **Ferio-1** in ML: `mlI s m → mlE m p → mlO s p`. -/
theorem ml_ferio_1 {s m p : α} (hsm : mlI s m) (hmp : mlE m p) : mlO s p :=
  McCollLaddAlgebra.conj_compl_of_conj_of_sub_compl hsm hmp

/-- **Baroko-2** in ML: `mlO s m → mlA p m → mlO s p`. -/
theorem ml_baroko_2 {s m p : α} (hsm : mlO s m) (hpm : mlA p m) : mlO s p :=
  McCollLaddAlgebra.conj_compl_of_conj_compl_of_sub hpm hsm

/-- **Dimatis-4** in ML: `mlA m s → mlI p m → mlI s p`. -/
theorem ml_dimatis_4 {s m p : α} (hms : mlA m s) (hpm : mlI p m) : mlI s p :=
  McCollLaddAlgebra.conj_symm (McCollLaddAlgebra.conj_of_conj_of_sub hpm hms)

/-- **Datisi-3** in ML: `mlI m s → mlA m p → mlI s p`. -/
theorem ml_datisi_3 {s m p : α} (hms : mlI m s) (hmp : mlA m p) : mlI s p :=
  McCollLaddAlgebra.conj_of_conj_of_sub (McCollLaddAlgebra.conj_symm hms) hmp

/-- **Ferison-3** in ML: `mlI m s → mlE m p → mlO s p`. -/
theorem ml_ferison_3 {s m p : α} (hms : mlI m s) (hmp : mlE m p) : mlO s p :=
  McCollLaddAlgebra.conj_of_conj_of_sub (McCollLaddAlgebra.conj_symm hms) hmp

/-- **Festino-2** in ML: `mlI s m → mlE p m → mlO s p`. -/
theorem ml_festino_2 {s m p : α} (hsm : mlI s m) (hpm : mlE p m) : mlO s p :=
  McCollLaddAlgebra.conj_compl_of_conj_of_sub_compl_right hsm hpm

/-- **Fresison-4** in ML: `mlI m s → mlE p m → mlO s p`. -/
theorem ml_fresison_4 {s m p : α} (hms : mlI m s) (hpm : mlE p m) : mlO s p :=
  McCollLaddAlgebra.conj_of_sub_compl_of_conj hpm hms

/-- **Fesapo-4** in ML: `mlA m s → mlE p m → mlStar m → mlO s p`. -/
theorem ml_fesapo_4 {s m p : α} (hms : mlA m s) (hpm : mlE p m) (hm : mlStar m) :
    mlO s p :=
  McCollLaddAlgebra.conj_compl_of_self_of_sub_compl_of_sub hm hpm hms

/-- **Cesare-2** in ML: `mlA s m → mlE p m → mlE s p`. -/
theorem ml_cesare_2 {s m p : α} (hsm : mlA s m) (hpm : mlE p m) : mlE s p :=
  McCollLaddAlgebra.sub_compl_of_sub_compl hpm hsm

/-- **Cesaro-2** in ML: `mlA s m → mlE p m → mlStar s → mlE s p ∧ mlO s p`. -/
theorem ml_cesaro_2 {s m p : α} (hsm : mlA s m) (hpm : mlE p m) (hs : mlStar s) :
    mlE s p ∧ mlO s p :=
  ⟨ml_cesare_2 hsm hpm, ml_subaltern_EO hs (ml_cesare_2 hsm hpm)⟩

/-- **Calemes-4** in ML: `mlE m s → mlA p m → mlE s p`. -/
theorem ml_calemes_4 {s m p : α} (hms : mlE m s) (hpm : mlA p m) : mlE s p :=
  McCollLaddAlgebra.sub_compl_of_sub_of_sub_compl_trans hpm hms

/-- **Calemos-4** in ML: `mlE m s → mlA p m → mlStar s → mlE s p ∧ mlO s p`. -/
theorem ml_calemos_4 {s m p : α} (hms : mlE m s) (hpm : mlA p m) (hs : mlStar s) :
    mlE s p ∧ mlO s p :=
  ⟨ml_calemes_4 hms hpm, ml_subaltern_EO hs (ml_calemes_4 hms hpm)⟩

end MLSyllogisms

section SetMLSyllogisms

variable {I : Type*}

/-- Set-theoretic **Barbara-1** via ML: `s ⊆ m → m ⊆ p → s ⊆ p`. -/
theorem set_ml_barbara_1 {s m p : Set I} (hsm : s ⊆ m) (hmp : m ⊆ p) : s ⊆ p :=
  (set_mlA s p).mp (ml_barbara_1 ((set_mlA s m).mpr hsm) ((set_mlA m p).mpr hmp))

/-- Set-theoretic **Barbari-1** via ML:
`s ⊆ m → m ⊆ p → s.Nonempty → s ⊆ p ∧ (s ∩ p).Nonempty`. -/
theorem set_ml_barbari_1 {s m p : Set I} (hsm : s ⊆ m) (hmp : m ⊆ p) (hs : s.Nonempty) :
    s ⊆ p ∧ (s ∩ p).Nonempty := by
  have h := ml_barbari_1 ((set_mlA s m).mpr hsm) ((set_mlA m p).mpr hmp) ((set_mlStar s).mpr hs)
  exact ⟨(set_mlA s p).mp h.1, (set_mlI s p).mp h.2⟩

/-- Set-theoretic **Celarent-1** via ML: `s ⊆ m → Disjoint m p → Disjoint s p`. -/
theorem set_ml_celarent_1 {s m p : Set I} (hsm : s ⊆ m) (hmp : Disjoint m p) :
    Disjoint s p :=
  (set_mlE s p).mp (ml_celarent_1 ((set_mlA s m).mpr hsm) ((set_mlE m p).mpr hmp))

/-- Set-theoretic **Celaront-1** via ML:
`s ⊆ m → Disjoint m p → s.Nonempty → Disjoint s p ∧ (s \ p).Nonempty`. -/
theorem set_ml_celaront_1 {s m p : Set I} (hsm : s ⊆ m) (hmp : Disjoint m p)
    (hs : s.Nonempty) : Disjoint s p ∧ (s \ p).Nonempty := by
  have h := ml_celaront_1 ((set_mlA s m).mpr hsm) ((set_mlE m p).mpr hmp)
    ((set_mlStar s).mpr hs)
  exact ⟨(set_mlE s p).mp h.1, (set_mlO s p).mp h.2⟩

/-- Set-theoretic **Camestres-2** via ML: `Disjoint s m → p ⊆ m → Disjoint s p`. -/
theorem set_ml_camestres_2 {s m p : Set I} (hsm : Disjoint s m) (hpm : p ⊆ m) :
    Disjoint s p :=
  (set_mlE s p).mp (ml_camestres_2 ((set_mlE s m).mpr hsm) ((set_mlA p m).mpr hpm))

/-- Set-theoretic **Camestros-2** via ML:
`Disjoint s m → p ⊆ m → s.Nonempty → Disjoint s p ∧ (s \ p).Nonempty`. -/
theorem set_ml_camestros_2 {s m p : Set I} (hsm : Disjoint s m) (hpm : p ⊆ m)
    (hs : s.Nonempty) : Disjoint s p ∧ (s \ p).Nonempty := by
  have h := ml_camestros_2 ((set_mlE s m).mpr hsm) ((set_mlA p m).mpr hpm)
    ((set_mlStar s).mpr hs)
  exact ⟨(set_mlE s p).mp h.1, (set_mlO s p).mp h.2⟩

/-- Set-theoretic **Bamalip-4** via ML:
`m ⊆ s → p ⊆ m → p.Nonempty → (s ∩ p).Nonempty`. -/
theorem set_ml_bamalip_4 {s m p : Set I} (hms : m ⊆ s) (hpm : p ⊆ m) (hp : p.Nonempty) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp
    (ml_bamalip_4 ((set_mlA m s).mpr hms) ((set_mlA p m).mpr hpm) ((set_mlStar p).mpr hp))

/-- Set-theoretic **Darapti-3** via ML:
`m ⊆ s → m ⊆ p → m.Nonempty → (s ∩ p).Nonempty`. -/
theorem set_ml_darapti_3 {s m p : Set I} (hms : m ⊆ s) (hmp : m ⊆ p) (hm : m.Nonempty) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp
    (ml_darapti_3 ((set_mlA m s).mpr hms) ((set_mlA m p).mpr hmp) ((set_mlStar m).mpr hm))

/-- Set-theoretic **Felapton-3** via ML:
`m ⊆ s → Disjoint m p → m.Nonempty → (s \ p).Nonempty`. -/
theorem set_ml_felapton_3 {s m p : Set I} (hms : m ⊆ s) (hmp : Disjoint m p)
    (hm : m.Nonempty) : (s \ p).Nonempty :=
  (set_mlO s p).mp
    (ml_felapton_3 ((set_mlA m s).mpr hms) ((set_mlE m p).mpr hmp) ((set_mlStar m).mpr hm))

/-- Set-theoretic **Disamis-3** via ML:
`m ⊆ s → (m ∩ p).Nonempty → (s ∩ p).Nonempty`. -/
theorem set_ml_disamis_3 {s m p : Set I} (hms : m ⊆ s) (hmp : (m ∩ p).Nonempty) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp (ml_disamis_3 ((set_mlA m s).mpr hms) ((set_mlI m p).mpr hmp))

/-- Set-theoretic **Bokardo-3** via ML:
`m ⊆ s → (m \ p).Nonempty → (s \ p).Nonempty`. -/
theorem set_ml_bokardo_3 {s m p : Set I} (hms : m ⊆ s) (hmp : (m \ p).Nonempty) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_bokardo_3 ((set_mlA m s).mpr hms) ((set_mlO m p).mpr hmp))

/-- Set-theoretic **Darii-1** via ML:
`(s ∩ m).Nonempty → m ⊆ p → (s ∩ p).Nonempty`. -/
theorem set_ml_darii_1 {s m p : Set I} (hsm : (s ∩ m).Nonempty) (hmp : m ⊆ p) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp (ml_darii_1 ((set_mlI s m).mpr hsm) ((set_mlA m p).mpr hmp))

/-- Set-theoretic **Ferio-1** via ML:
`(s ∩ m).Nonempty → Disjoint m p → (s \ p).Nonempty`. -/
theorem set_ml_ferio_1 {s m p : Set I} (hsm : (s ∩ m).Nonempty) (hmp : Disjoint m p) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_ferio_1 ((set_mlI s m).mpr hsm) ((set_mlE m p).mpr hmp))

/-- Set-theoretic **Baroko-2** via ML:
`(s \ m).Nonempty → p ⊆ m → (s \ p).Nonempty`. -/
theorem set_ml_baroko_2 {s m p : Set I} (hsm : (s \ m).Nonempty) (hpm : p ⊆ m) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_baroko_2 ((set_mlO s m).mpr hsm) ((set_mlA p m).mpr hpm))

/-- Set-theoretic **Dimatis-4** via ML:
`m ⊆ s → (p ∩ m).Nonempty → (s ∩ p).Nonempty`. -/
theorem set_ml_dimatis_4 {s m p : Set I} (hms : m ⊆ s) (hpm : (p ∩ m).Nonempty) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp (ml_dimatis_4 ((set_mlA m s).mpr hms) ((set_mlI p m).mpr hpm))

/-- Set-theoretic **Datisi-3** via ML:
`(m ∩ s).Nonempty → m ⊆ p → (s ∩ p).Nonempty`. -/
theorem set_ml_datisi_3 {s m p : Set I} (hms : (m ∩ s).Nonempty) (hmp : m ⊆ p) :
    (s ∩ p).Nonempty :=
  (set_mlI s p).mp (ml_datisi_3 ((set_mlI m s).mpr hms) ((set_mlA m p).mpr hmp))

/-- Set-theoretic **Ferison-3** via ML:
`(m ∩ s).Nonempty → Disjoint m p → (s \ p).Nonempty`. -/
theorem set_ml_ferison_3 {s m p : Set I} (hms : (m ∩ s).Nonempty) (hmp : Disjoint m p) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_ferison_3 ((set_mlI m s).mpr hms) ((set_mlE m p).mpr hmp))

/-- Set-theoretic **Festino-2** via ML:
`(s ∩ m).Nonempty → Disjoint p m → (s \ p).Nonempty`. -/
theorem set_ml_festino_2 {s m p : Set I} (hsm : (s ∩ m).Nonempty) (hpm : Disjoint p m) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_festino_2 ((set_mlI s m).mpr hsm) ((set_mlE p m).mpr hpm))

/-- Set-theoretic **Fresison-4** via ML:
`(m ∩ s).Nonempty → Disjoint p m → (s \ p).Nonempty`. -/
theorem set_ml_fresison_4 {s m p : Set I} (hms : (m ∩ s).Nonempty) (hpm : Disjoint p m) :
    (s \ p).Nonempty :=
  (set_mlO s p).mp (ml_fresison_4 ((set_mlI m s).mpr hms) ((set_mlE p m).mpr hpm))

/-- Set-theoretic **Fesapo-4** via ML:
`m ⊆ s → Disjoint p m → m.Nonempty → (s \ p).Nonempty`. -/
theorem set_ml_fesapo_4 {s m p : Set I} (hms : m ⊆ s) (hpm : Disjoint p m)
    (hm : m.Nonempty) : (s \ p).Nonempty :=
  (set_mlO s p).mp
    (ml_fesapo_4 ((set_mlA m s).mpr hms) ((set_mlE p m).mpr hpm) ((set_mlStar m).mpr hm))

/-- Set-theoretic **Cesare-2** via ML: `s ⊆ m → Disjoint p m → Disjoint s p`. -/
theorem set_ml_cesare_2 {s m p : Set I} (hsm : s ⊆ m) (hpm : Disjoint p m) :
    Disjoint s p :=
  (set_mlE s p).mp (ml_cesare_2 ((set_mlA s m).mpr hsm) ((set_mlE p m).mpr hpm))

/-- Set-theoretic **Cesaro-2** via ML:
`s ⊆ m → Disjoint p m → s.Nonempty → Disjoint s p ∧ (s \ p).Nonempty`. -/
theorem set_ml_cesaro_2 {s m p : Set I} (hsm : s ⊆ m) (hpm : Disjoint p m)
    (hs : s.Nonempty) : Disjoint s p ∧ (s \ p).Nonempty := by
  have h := ml_cesaro_2 ((set_mlA s m).mpr hsm) ((set_mlE p m).mpr hpm)
    ((set_mlStar s).mpr hs)
  exact ⟨(set_mlE s p).mp h.1, (set_mlO s p).mp h.2⟩

/-- Set-theoretic **Calemes-4** via ML: `Disjoint m s → p ⊆ m → Disjoint s p`. -/
theorem set_ml_calemes_4 {s m p : Set I} (hms : Disjoint m s) (hpm : p ⊆ m) :
    Disjoint s p :=
  (set_mlE s p).mp (ml_calemes_4 ((set_mlE m s).mpr hms) ((set_mlA p m).mpr hpm))

/-- Set-theoretic **Calemos-4** via ML:
`Disjoint m s → p ⊆ m → s.Nonempty → Disjoint s p ∧ (s \ p).Nonempty`. -/
theorem set_ml_calemos_4 {s m p : Set I} (hms : Disjoint m s) (hpm : p ⊆ m)
    (hs : s.Nonempty) : Disjoint s p ∧ (s \ p).Nonempty := by
  have h := ml_calemos_4 ((set_mlE m s).mpr hms) ((set_mlA p m).mpr hpm)
    ((set_mlStar s).mpr hs)
  exact ⟨(set_mlE s p).mp h.1, (set_mlO s p).mp h.2⟩

end SetMLSyllogisms

/-! ### Section 7.4: Minimal-Axiom Table 5 Matrix, Axiom Independence, and Non-Derivability -/

section MinimalAxiomMatrix

/-- Operational signature `(α, sub, conj)` for positive relational term algebras without
complementation, carrying universal inclusion `sub` and particular conjointness `conj`. -/
class SubConjAlgebra (α : Type*) where
  /-- Graph of universal inclusion relation `sub b c` ("every `b` is `c`"). -/
  subSet : Set (α × α)
  /-- Graph of particular conjointness relation `conj b c` ("some `b` is `c`"). -/
  conjSet : Set (α × α)

/-- Universal inclusion relation `sub b c` ("every `b` is `c`"), defined as
`(b, c) ∈ subSet`. -/
abbrev SubConjAlgebra.sub {α : Type*} [SubConjAlgebra α] (b c : α) : Prop :=
  (b, c) ∈ SubConjAlgebra.subSet

/-- Particular conjointness relation `conj b c` ("some `b` is `c`"), defined as
`(b, c) ∈ conjSet`. -/
abbrev SubConjAlgebra.conj {α : Type*} [SubConjAlgebra α] (b c : α) : Prop :=
  (b, c) ∈ SubConjAlgebra.conjSet

/-- Operational signature `(α, sub, conj, compl)` for relational term algebras equipped with term
complementation `compl`. -/
class RelTermAlgebra (α : Type*) extends SubConjAlgebra α where
  /-- Term complementation operation on `α`. -/
  compl : α → α

/-- Relational term algebra satisfying **(ML4)** transitivity of universal inclusion:
`sub b c → sub c d → sub b d`. -/
class TransSubAlgebra (α : Type*) [SubConjAlgebra α] : Prop where
  /-- Transitivity of universal inclusion (Barbara-1). -/
  sub_trans : ∀ {b c d : α},
    SubConjAlgebra.sub b c → SubConjAlgebra.sub c d → SubConjAlgebra.sub b d

/-- Relational term algebra satisfying **(ML5)** covariance of conjointness in its right
argument: `conj b c → sub c d → conj b d`. -/
class DariiConjointAlgebra (α : Type*) [SubConjAlgebra α] : Prop where
  /-- Right covariance of conjointness (Darii-1). -/
  conj_of_conj_of_sub : ∀ {b c d : α},
    SubConjAlgebra.conj b c → SubConjAlgebra.sub c d → SubConjAlgebra.conj b d

/-- Relational term algebra satisfying **(ML1)** symmetry of conjointness:
`conj b c → conj c b`. -/
class SymmConjointAlgebra (α : Type*) [SubConjAlgebra α] : Prop where
  /-- Symmetry of conjointness (I-conversion). -/
  conj_symm : ∀ {b c : α}, SubConjAlgebra.conj b c → SubConjAlgebra.conj c b

/-- Relational term algebra satisfying **(ML3)** universal negative conversion:
`sub b (compl c) ↔ sub c (compl b)`. -/
class ETransSubAlgebra (α : Type*) [RelTermAlgebra α] : Prop where
  /-- Conversion of universal exclusion (E-transposition). -/
  sub_compl_iff : ∀ b c : α,
    SubConjAlgebra.sub b (RelTermAlgebra.compl c) ↔
      SubConjAlgebra.sub c (RelTermAlgebra.compl b)

/-- Relational term algebra satisfying **(ML2)** universal affirmative contraposition:
`sub b c ↔ sub (compl c) (compl b)`. -/
class ATransSubAlgebra (α : Type*) [RelTermAlgebra α] : Prop where
  /-- Contraposition of universal inclusion (A-transposition). -/
  sub_iff_compl : ∀ b c : α,
    SubConjAlgebra.sub b c ↔
      SubConjAlgebra.sub (RelTermAlgebra.compl c) (RelTermAlgebra.compl b)

/-- Every `TermLogic.McCollLaddAlgebra` induces a `RelTermAlgebra`. -/
instance (priority := 100) McCollLaddAlgebra.instRelTermAlgebra
    {α : Type*} [McCollLaddAlgebra α] : RelTermAlgebra α where
  subSet := McCollLaddAlgebra.subSet
  conjSet := McCollLaddAlgebra.conjSet
  compl := McCollLaddAlgebra.compl

/-- Every `TermLogic.McCollLaddAlgebra` satisfies `TransSubAlgebra`. -/
instance McCollLaddAlgebra.instTransSubAlgebra
    {α : Type*} [McCollLaddAlgebra α] : TransSubAlgebra α where
  sub_trans := McCollLaddAlgebra.sub_trans

/-- Every `TermLogic.McCollLaddAlgebra` satisfies `DariiConjointAlgebra`. -/
instance McCollLaddAlgebra.instDariiConjointAlgebra
    {α : Type*} [McCollLaddAlgebra α] : DariiConjointAlgebra α where
  conj_of_conj_of_sub := McCollLaddAlgebra.conj_of_conj_of_sub

/-- Every `TermLogic.McCollLaddAlgebra` satisfies `SymmConjointAlgebra`. -/
instance McCollLaddAlgebra.instSymmConjointAlgebra
    {α : Type*} [McCollLaddAlgebra α] : SymmConjointAlgebra α where
  conj_symm := McCollLaddAlgebra.conj_symm

/-- Every `TermLogic.McCollLaddAlgebra` satisfies `ETransSubAlgebra`. -/
instance McCollLaddAlgebra.instETransSubAlgebra
    {α : Type*} [McCollLaddAlgebra α] : ETransSubAlgebra α where
  sub_compl_iff := McCollLaddAlgebra.sub_compl_iff

/-- Every `TermLogic.McCollLaddAlgebra` satisfies `ATransSubAlgebra`. -/
instance McCollLaddAlgebra.instATransSubAlgebra
    {α : Type*} [McCollLaddAlgebra α] : ATransSubAlgebra α where
  sub_iff_compl := McCollLaddAlgebra.sub_iff_compl

/-- Universal affirmative form `relA b c` in a `SubConjAlgebra`: `sub b c`. -/
def relA {α : Type*} [SubConjAlgebra α] (b c : α) : Prop :=
  SubConjAlgebra.sub b c

/-- Particular affirmative form `relI b c` in a `SubConjAlgebra`: `conj b c`. -/
def relI {α : Type*} [SubConjAlgebra α] (b c : α) : Prop :=
  SubConjAlgebra.conj b c

/-- Inhabitation form `relStar b` in a `SubConjAlgebra`: `conj b b`. -/
def relStar {α : Type*} [SubConjAlgebra α] (b : α) : Prop :=
  SubConjAlgebra.conj b b

/-- Universal negative form `relE b c` in a `RelTermAlgebra`: `sub b (compl c)`. -/
def relE {α : Type*} [RelTermAlgebra α] (b c : α) : Prop :=
  SubConjAlgebra.sub b (RelTermAlgebra.compl c)

/-- Particular negative form `relO b c` in a `RelTermAlgebra`: `conj b (compl c)`. -/
def relO {α : Type*} [RelTermAlgebra α] (b c : α) : Prop :=
  SubConjAlgebra.conj b (RelTermAlgebra.compl c)

/-- Definitional expansion of `relA`. -/
lemma relA_def {α : Type*} [SubConjAlgebra α] (b c : α) :
    relA b c = SubConjAlgebra.sub b c := rfl

/-- Definitional expansion of `relI`. -/
lemma relI_def {α : Type*} [SubConjAlgebra α] (b c : α) :
    relI b c = SubConjAlgebra.conj b c := rfl

/-- Definitional expansion of `relStar`. -/
lemma relStar_def {α : Type*} [SubConjAlgebra α] (b : α) :
    relStar b = SubConjAlgebra.conj b b := rfl

/-- Definitional expansion of `relE`. -/
lemma relE_def {α : Type*} [RelTermAlgebra α] (b c : α) :
    relE b c = SubConjAlgebra.sub b (RelTermAlgebra.compl c) := rfl

/-- Definitional expansion of `relO`. -/
lemma relO_def {α : Type*} [RelTermAlgebra α] (b c : α) :
    relO b c = SubConjAlgebra.conj b (RelTermAlgebra.compl c) := rfl

/-- Relational characterization of `relA`. -/
@[simp]
theorem relA_iff {α : Type*} [SubConjAlgebra α] (b c : α) :
    relA b c ↔ SubConjAlgebra.sub b c := Iff.rfl

/-- Relational characterization of `relI`. -/
@[simp]
theorem relI_iff {α : Type*} [SubConjAlgebra α] (b c : α) :
    relI b c ↔ SubConjAlgebra.conj b c := Iff.rfl

/-- Relational characterization of `relStar`. -/
@[simp]
theorem relStar_iff {α : Type*} [SubConjAlgebra α] (b : α) :
    relStar b ↔ SubConjAlgebra.conj b b := Iff.rfl

/-- Relational characterization of `relE`. -/
@[simp]
theorem relE_iff {α : Type*} [RelTermAlgebra α] (b c : α) :
    relE b c ↔ SubConjAlgebra.sub b (RelTermAlgebra.compl c) := Iff.rfl

/-- Relational characterization of `relO`. -/
@[simp]
theorem relO_iff {α : Type*} [RelTermAlgebra α] (b c : α) :
    relO b c ↔ SubConjAlgebra.conj b (RelTermAlgebra.compl c) := Iff.rfl

/-- In any `McCollLaddAlgebra`, `mlA b c` coincides definitionally with `relA b c`. -/
theorem mlA_eq_relA {α : Type*} [McCollLaddAlgebra α] (b c : α) :
    mlA b c = relA b c := rfl

/-- In any `McCollLaddAlgebra`, `mlE b c` coincides definitionally with `relE b c`. -/
theorem mlE_eq_relE {α : Type*} [McCollLaddAlgebra α] (b c : α) :
    mlE b c = relE b c := rfl

/-- In any `McCollLaddAlgebra`, `mlI b c` coincides definitionally with `relI b c`. -/
theorem mlI_eq_relI {α : Type*} [McCollLaddAlgebra α] (b c : α) :
    mlI b c = relI b c := rfl

/-- In any `McCollLaddAlgebra`, `mlO b c` coincides definitionally with `relO b c`. -/
theorem mlO_eq_relO {α : Type*} [McCollLaddAlgebra α] (b c : α) :
    mlO b c = relO b c := rfl

/-- In any `McCollLaddAlgebra`, `mlStar b` coincides definitionally with `relStar b`. -/
theorem mlStar_eq_relStar {α : Type*} [McCollLaddAlgebra α] (b : α) :
    mlStar b = relStar b := rfl

/-- Minimal-axiom Disamis-3 helper using only `(ML5)` (`DariiConjointAlgebra`) and `(ML1)`
(`SymmConjointAlgebra`). -/
private lemma rel_disamis {α : Type*} [SubConjAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α] {b c d : α}
    (hcb : relI c b) (hcd : relA c d) : relI d b :=
  SymmConjointAlgebra.conj_symm
    (DariiConjointAlgebra.conj_of_conj_of_sub (SymmConjointAlgebra.conj_symm hcb) hcd)

/-- Minimal-axiom proof of **Barbara-1**, using only `(ML4)` (`TransSubAlgebra`). -/
theorem mlMin_barbara_1 {α : Type*} [SubConjAlgebra α] [TransSubAlgebra α]
    {s m p : α} (hsm : relA s m) (hmp : relA m p) : relA s p :=
  TransSubAlgebra.sub_trans hsm hmp

/-- Minimal-axiom proof of **Barbari-1**, using only `(ML4)` and `(ML5)`. -/
theorem mlMin_barbari_1 {α : Type*} [SubConjAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α]
    {s m p : α} (hsm : relA s m) (hmp : relA m p) (hs : relStar s) :
    relA s p ∧ relI s p :=
  ⟨mlMin_barbara_1 hsm hmp,
    DariiConjointAlgebra.conj_of_conj_of_sub hs (mlMin_barbara_1 hsm hmp)⟩

/-- Minimal-axiom proof of **Celarent-1**, using only `(ML4)`. -/
theorem mlMin_celarent_1 {α : Type*} [RelTermAlgebra α] [TransSubAlgebra α]
    {s m p : α} (hsm : relA s m) (hmp : relE m p) : relE s p :=
  TransSubAlgebra.sub_trans hsm hmp

/-- Minimal-axiom proof of **Celaront-1**, using only `(ML4)` and `(ML5)`. -/
theorem mlMin_celaront_1 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α]
    {s m p : α} (hsm : relA s m) (hmp : relE m p) (hs : relStar s) :
    relE s p ∧ relO s p :=
  ⟨mlMin_celarent_1 hsm hmp,
    DariiConjointAlgebra.conj_of_conj_of_sub hs (mlMin_celarent_1 hsm hmp)⟩

/-- Minimal-axiom proof of **Camestres-2**, using only `(ML4)` and `(ML2)`. -/
theorem mlMin_camestres_2 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [ATransSubAlgebra α]
    {s m p : α} (hsm : relE s m) (hpm : relA p m) : relE s p :=
  TransSubAlgebra.sub_trans hsm ((ATransSubAlgebra.sub_iff_compl p m).mp hpm)

/-- Minimal-axiom proof of **Camestros-2**, using only `(ML4)`, `(ML5)`, and `(ML2)`. -/
theorem mlMin_camestros_2 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α] [ATransSubAlgebra α]
    {s m p : α} (hsm : relE s m) (hpm : relA p m) (hs : relStar s) :
    relE s p ∧ relO s p :=
  ⟨mlMin_camestres_2 hsm hpm,
    DariiConjointAlgebra.conj_of_conj_of_sub hs (mlMin_camestres_2 hsm hpm)⟩

/-- Minimal-axiom proof of **Bamalip-4**, using only `(ML4)`, `(ML5)`, and `(ML1)`. -/
theorem mlMin_bamalip_4 {α : Type*} [SubConjAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hpm : relA p m) (hp : relStar p) :
    relI s p :=
  rel_disamis hp (TransSubAlgebra.sub_trans hpm hms)

/-- Minimal-axiom proof of **Darapti-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_darapti_3 {α : Type*} [SubConjAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hmp : relA m p) (hm : relStar m) :
    relI s p :=
  rel_disamis (DariiConjointAlgebra.conj_of_conj_of_sub hm hmp) hms

/-- Minimal-axiom proof of **Felapton-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_felapton_3 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hmp : relE m p) (hm : relStar m) :
    relO s p :=
  rel_disamis (DariiConjointAlgebra.conj_of_conj_of_sub hm hmp) hms

/-- Minimal-axiom proof of **Disamis-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_disamis_3 {α : Type*} [SubConjAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hmp : relI m p) : relI s p :=
  rel_disamis hmp hms

/-- Minimal-axiom proof of **Bokardo-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_bokardo_3 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hmp : relO m p) : relO s p :=
  rel_disamis hmp hms

/-- Minimal-axiom proof of **Darii-1**, using only `(ML5)`. -/
theorem mlMin_darii_1 {α : Type*} [SubConjAlgebra α] [DariiConjointAlgebra α]
    {s m p : α} (hsm : relI s m) (hmp : relA m p) : relI s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub hsm hmp

/-- Minimal-axiom proof of **Ferio-1**, using only `(ML5)`. -/
theorem mlMin_ferio_1 {α : Type*} [RelTermAlgebra α] [DariiConjointAlgebra α]
    {s m p : α} (hsm : relI s m) (hmp : relE m p) : relO s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub hsm hmp

/-- Minimal-axiom proof of **Baroko-2**, using only `(ML5)` and `(ML2)`. -/
theorem mlMin_baroko_2 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [ATransSubAlgebra α]
    {s m p : α} (hsm : relO s m) (hpm : relA p m) : relO s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub hsm ((ATransSubAlgebra.sub_iff_compl p m).mp hpm)

/-- Minimal-axiom proof of **Dimatis-4**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_dimatis_4 {α : Type*} [SubConjAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relA m s) (hpm : relI p m) : relI s p :=
  SymmConjointAlgebra.conj_symm (DariiConjointAlgebra.conj_of_conj_of_sub hpm hms)

/-- Minimal-axiom proof of **Datisi-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_datisi_3 {α : Type*} [SubConjAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relI m s) (hmp : relA m p) : relI s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub (SymmConjointAlgebra.conj_symm hms) hmp

/-- Minimal-axiom proof of **Ferison-3**, using only `(ML5)` and `(ML1)`. -/
theorem mlMin_ferison_3 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α]
    {s m p : α} (hms : relI m s) (hmp : relE m p) : relO s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub (SymmConjointAlgebra.conj_symm hms) hmp

/-- Minimal-axiom proof of **Festino-2**, using only `(ML5)` and `(ML3)`. -/
theorem mlMin_festino_2 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hsm : relI s m) (hpm : relE p m) : relO s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub hsm ((ETransSubAlgebra.sub_compl_iff p m).mp hpm)

/-- Minimal-axiom proof of **Fresison-4**, using only `(ML5)`, `(ML1)`, and `(ML3)`. -/
theorem mlMin_fresison_4 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hms : relI m s) (hpm : relE p m) : relO s p :=
  DariiConjointAlgebra.conj_of_conj_of_sub (SymmConjointAlgebra.conj_symm hms)
    ((ETransSubAlgebra.sub_compl_iff p m).mp hpm)

/-- Minimal-axiom proof of **Fesapo-4**, using only `(ML5)`, `(ML1)`, and `(ML3)`. -/
theorem mlMin_fesapo_4 {α : Type*} [RelTermAlgebra α]
    [DariiConjointAlgebra α] [SymmConjointAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hms : relA m s) (hpm : relE p m) (hm : relStar m) :
    relO s p :=
  rel_disamis
    (DariiConjointAlgebra.conj_of_conj_of_sub hm ((ETransSubAlgebra.sub_compl_iff p m).mp hpm))
    hms

/-- Minimal-axiom proof of **Cesare-2**, using only `(ML4)` and `(ML3)`. -/
theorem mlMin_cesare_2 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hsm : relA s m) (hpm : relE p m) : relE s p :=
  TransSubAlgebra.sub_trans hsm ((ETransSubAlgebra.sub_compl_iff p m).mp hpm)

/-- Minimal-axiom proof of **Cesaro-2**, using only `(ML4)`, `(ML5)`, and `(ML3)`. -/
theorem mlMin_cesaro_2 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hsm : relA s m) (hpm : relE p m) (hs : relStar s) :
    relE s p ∧ relO s p :=
  ⟨mlMin_cesare_2 hsm hpm,
    DariiConjointAlgebra.conj_of_conj_of_sub hs (mlMin_cesare_2 hsm hpm)⟩

/-- Minimal-axiom proof of **Calemes-4**, using only `(ML4)` and `(ML3)`. -/
theorem mlMin_calemes_4 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hms : relE m s) (hpm : relA p m) : relE s p :=
  (ETransSubAlgebra.sub_compl_iff p s).mp (TransSubAlgebra.sub_trans hpm hms)

/-- Minimal-axiom proof of **Calemos-4**, using only `(ML4)`, `(ML5)`, and `(ML3)`. -/
theorem mlMin_calemos_4 {α : Type*} [RelTermAlgebra α]
    [TransSubAlgebra α] [DariiConjointAlgebra α] [ETransSubAlgebra α]
    {s m p : α} (hms : relE m s) (hpm : relA p m) (hs : relStar s) :
    relE s p ∧ relO s p :=
  ⟨mlMin_calemes_4 hms hpm,
    DariiConjointAlgebra.conj_of_conj_of_sub hs (mlMin_calemes_4 hms hpm)⟩

end MinimalAxiomMatrix

section IndependenceAndNonDerivability

private def fin5M3Sub (b c : Fin 5) : Bool :=
  b == 0 || c == 4 || b == c

private def fin5M3Conj (b c : Fin 5) : Bool :=
  b == 4 && c == 4

private def fin5M3Compl (b : Fin 5) : Fin 5 :=
  if b = 0 then 4
  else if b = 4 then 0
  else if b = 1 then 2
  else if b = 2 then 3
  else 1

private def fin3NonTransSub (b c : Fin 3) : Bool :=
  (b == 0 && c == 1) || (b == 1 && c == 2)

/-- Independence of **(ML1)** (I-conversion): witnessed on `Bool` by `sub := (· ≤ ·)`,
`conj _ c := (c = true)`, and `compl := not`, which satisfies `(ML2)`–`(ML5)` while
`conj false true` holds and `conj true false` fails. -/
theorem ml1_independent :
    ∃ (α : Type) (sub : α → α → Prop) (conj : α → α → Prop) (compl : α → α),
      ¬ (∀ b c, conj b c → conj c b) ∧
      (∀ b c, sub b c ↔ sub (compl c) (compl b)) ∧
      (∀ b c, sub b (compl c) ↔ sub c (compl b)) ∧
      (∀ b c d, sub b c → sub c d → sub b d) ∧
      (∀ b c d, conj b c → sub c d → conj b d) := by
  refine ⟨Bool, (· ≤ ·), fun _ c ↦ c = true, not, ?_⟩
  decide

/-- Independence of **(ML2)** (A-transposition): witnessed on `Bool` by `sub := (· ≤ ·)`,
`conj b c := (b = true ∧ c = true)`, and `compl _ := true`, which satisfies `(ML1)` and
`(ML3)`–`(ML5)` while `¬ (true ≤ false)` yet `compl false ≤ compl true`. -/
theorem ml2_independent :
    ∃ (α : Type) (sub : α → α → Prop) (conj : α → α → Prop) (compl : α → α),
      (∀ b c, conj b c → conj c b) ∧
      ¬ (∀ b c, sub b c ↔ sub (compl c) (compl b)) ∧
      (∀ b c, sub b (compl c) ↔ sub c (compl b)) ∧
      (∀ b c d, sub b c → sub c d → sub b d) ∧
      (∀ b c d, conj b c → sub c d → conj b d) := by
  refine ⟨Bool, (· ≤ ·), fun b c ↦ b = true ∧ c = true, fun _ ↦ true, ?_⟩
  decide

/-- Independence of **(ML3)** (E-transposition): witnessed on the 5-element diamond lattice `M₃`
(`Fin 5`) with `0 < {1, 2, 3} < 4` and cyclic atom permutation `1 ↦ 2 ↦ 3 ↦ 1`, which satisfies
`(ML1)`, `(ML2)`, `(ML4)`, and `(ML5)` while `sub 2 (compl 1)` holds and `sub 1 (compl 2)`
fails. -/
theorem ml3_independent :
    ∃ (α : Type) (sub : α → α → Prop) (conj : α → α → Prop) (compl : α → α),
      (∀ b c, conj b c → conj c b) ∧
      (∀ b c, sub b c ↔ sub (compl c) (compl b)) ∧
      ¬ (∀ b c, sub b (compl c) ↔ sub c (compl b)) ∧
      (∀ b c d, sub b c → sub c d → sub b d) ∧
      (∀ b c d, conj b c → sub c d → conj b d) := by
  refine ⟨Fin 5, fun b c ↦ fin5M3Sub b c = true, fun b c ↦ fin5M3Conj b c = true,
    fin5M3Compl, ?_⟩
  decide

/-- Independence of **(ML4)** (Barbara-1 transitivity): witnessed on `Fin 3` by
`sub b c := ((b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 2))`, `conj _ _ := True`, and `compl b := 2 - b`,
which satisfies `(ML1)`–`(ML3)` and `(ML5)` while `sub 0 1` and `sub 1 2` hold yet `¬ sub 0 2`. -/
theorem ml4_independent :
    ∃ (α : Type) (sub : α → α → Prop) (conj : α → α → Prop) (compl : α → α),
      (∀ b c, conj b c → conj c b) ∧
      (∀ b c, sub b c ↔ sub (compl c) (compl b)) ∧
      (∀ b c, sub b (compl c) ↔ sub c (compl b)) ∧
      ¬ (∀ b c d, sub b c → sub c d → sub b d) ∧
      (∀ b c d, conj b c → sub c d → conj b d) := by
  refine ⟨Fin 3, fun b c ↦ fin3NonTransSub b c = true, fun _ _ ↦ True, fun b ↦ 2 - b, ?_⟩
  decide

/-- Independence of **(ML5)** (Darii-1 right covariance): witnessed on `Bool` by `sub := (· ≤ ·)`,
`conj := (· = ·)`, and `compl := not`, which satisfies `(ML1)`–`(ML4)` while `conj false false`
and `sub false true` hold yet `¬ conj false true`. -/
theorem ml5_independent :
    ∃ (α : Type) (sub : α → α → Prop) (conj : α → α → Prop) (compl : α → α),
      (∀ b c, conj b c → conj c b) ∧
      (∀ b c, sub b c ↔ sub (compl c) (compl b)) ∧
      (∀ b c, sub b (compl c) ↔ sub c (compl b)) ∧
      (∀ b c d, sub b c → sub c d → sub b d) ∧
      ¬ (∀ b c d, conj b c → sub c d → conj b d) := by
  refine ⟨Bool, (· ≤ ·), (· = ·), not, ?_⟩
  decide

@[instance_reducible]
private def emptySubFullConjBool : McCollLaddAlgebra Bool where
  subSet := ∅
  conjSet := Set.univ
  compl := not
  conj_symm h := h
  sub_iff_compl _ _ := Iff.rfl
  sub_compl_iff _ _ := Iff.rfl
  sub_trans h _ := h
  conj_of_conj_of_sub h _ := h

@[instance_reducible]
private def fullSubFullConjBool : McCollLaddAlgebra Bool where
  subSet := Set.univ
  conjSet := Set.univ
  compl := not
  conj_symm h := h
  sub_iff_compl _ _ := Iff.rfl
  sub_compl_iff _ _ := Iff.rfl
  sub_trans _ h := h
  conj_of_conj_of_sub h _ := h

@[instance_reducible]
private def fin3TopConjAlgebra : McCollLaddAlgebra (Fin 3) where
  subSet := {p | p.1 ≤ p.2}
  conjSet := {p | p.1 = 2 ∧ p.2 = 2}
  compl b := 2 - b
  conj_symm {b c} h := by dsimp only [Set.mem_ofPred_eq] at h ⊢; revert b c h; decide
  sub_iff_compl b c := by dsimp only [Set.mem_ofPred_eq]; revert b c; decide
  sub_compl_iff b c := by dsimp only [Set.mem_ofPred_eq]; revert b c; decide
  sub_trans {b c d} hbc hcd := by
    dsimp only [Set.mem_ofPred_eq] at hbc hcd ⊢; revert b c d hbc hcd; decide
  conj_of_conj_of_sub {b c d} hbc hcd := by
    dsimp only [Set.mem_ofPred_eq] at hbc hcd ⊢; revert b c d hbc hcd; decide

/-- Non-derivability in `McCollLaddAlgebra` of a bottom element `e` (`∀ b, sub e b`): witnessed
by `emptySubFullConjBool`. -/
theorem ml_not_provable_bottom_term :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α], ∃ e : α, ∀ b : α, McCollLaddAlgebra.sub e b := by
  intro h
  obtain ⟨_, he⟩ := @h Bool emptySubFullConjBool
  exact he true

/-- Non-derivability in `McCollLaddAlgebra` of a universally non-conjoint element `e`
(`∀ b, ¬ conj e b`): witnessed by `emptySubFullConjBool`. -/
theorem ml_not_provable_disjoint_all_term :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α], ∃ e : α, ∀ b : α, ¬ McCollLaddAlgebra.conj e b := by
  intro h
  obtain ⟨_, he⟩ := @h Bool emptySubFullConjBool
  exact he true trivial

/-- Non-derivability in `McCollLaddAlgebra` of an empty term `e` satisfying
`(∀ b, sub e b) ∧ (∀ b, ¬ conj e b)`: witnessed by `emptySubFullConjBool`. -/
theorem ml_not_provable_empty_term :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α],
      ∃ e : α, (∀ b : α, McCollLaddAlgebra.sub e b) ∧
        (∀ b : α, ¬ McCollLaddAlgebra.conj e b) := by
  intro h
  obtain ⟨_, he, _⟩ := @h Bool emptySubFullConjBool
  exact he true

/-- Non-derivability in `McCollLaddAlgebra` of a universal top term `u` (`∀ b, sub b u`):
witnessed by `emptySubFullConjBool`. -/
theorem ml_not_provable_top_term :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α], ∃ u : α, ∀ b : α, McCollLaddAlgebra.sub b u := by
  intro h
  obtain ⟨_, hu⟩ := @h Bool emptySubFullConjBool
  exact hu true

/-- Non-derivability in `McCollLaddAlgebra` of reflexivity `∀ b, sub b b`: witnessed by
`emptySubFullConjBool`. -/
theorem ml_not_provable_sub_refl :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α), McCollLaddAlgebra.sub b b := by
  intro h
  exact @h Bool emptySubFullConjBool true

/-- Non-derivability in `McCollLaddAlgebra` of antisymmetry
`∀ b c, sub b c → sub c b → b = c`: witnessed by `fullSubFullConjBool`. -/
theorem ml_not_provable_sub_antisymm :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.sub b c → McCollLaddAlgebra.sub c b → b = c := by
  intro h
  have heq : (false : Bool) = true := @h Bool fullSubFullConjBool false true trivial trivial
  cases heq

/-- Non-derivability in `McCollLaddAlgebra` of the bridge equivalence
`∀ b c, sub b c ↔ ¬ conj b (compl c)`: witnessed by `fullSubFullConjBool`. -/
theorem ml_not_provable_sub_iff_not_conj_compl :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.sub b c ↔ ¬ McCollLaddAlgebra.conj b (McCollLaddAlgebra.compl c) := by
  intro h
  exact ((@h Bool fullSubFullConjBool true true).mp trivial) trivial

/-- Non-derivability in `McCollLaddAlgebra` of the bridge equivalence
`∀ b c, conj b c ↔ ¬ sub b (compl c)`: witnessed by `fullSubFullConjBool`. -/
theorem ml_not_provable_conj_iff_not_sub_compl :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.conj b c ↔ ¬ McCollLaddAlgebra.sub b (McCollLaddAlgebra.compl c) := by
  intro h
  exact ((@h Bool fullSubFullConjBool true true).mp trivial) trivial

/-- Non-derivability in `McCollLaddAlgebra` of left term inhabitation
`∀ b c, conj b c → conj b b`: witnessed by `TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right`
and `(ML1)`. -/
theorem ml_not_provable_conj_self_left :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.conj b c → McCollLaddAlgebra.conj b b := by
  intro h
  obtain ⟨M, b, c, hbc, hcc⟩ := TermLogic.exists_mcCollLaddAlgebra_not_conj_self_right
  exact hcc (@h Bool M c b (@McCollLaddAlgebra.conj_symm Bool M b c hbc))

/-- Non-derivability in `McCollLaddAlgebra` of right term inhabitation
`∀ b c, conj b c → conj c c`. -/
theorem ml_not_provable_conj_self_right :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b c : α),
      McCollLaddAlgebra.conj b c → McCollLaddAlgebra.conj c c :=
  TermLogic.not_forall_conj_self_of_conj

/-- Non-derivability in `McCollLaddAlgebra` of complementation involution
`∀ b, compl (compl b) = b`: witnessed via `LeibnizCayleyAlgebra.toMcCollLaddAlgebra` on
`TermLogic.exists_nonInvolution_leibnizCayleyAlgebra`. -/
theorem ml_not_provable_involution :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      McCollLaddAlgebra.compl (McCollLaddAlgebra.compl b) = b := by
  intro h
  obtain ⟨L, ⟨b, hb⟩, _⟩ := TermLogic.exists_nonInvolution_leibnizCayleyAlgebra
  exact hb (@h (Fin 4) (@TermLogic.LeibnizCayleyAlgebra.toMcCollLaddAlgebra (Fin 4) L) b)

/-- Non-derivability in `McCollLaddAlgebra` of positive identity `∀ b, sub b b`: witnessed by
`emptySubFullConjBool`. -/
theorem ml_not_provable_positive_identity :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α), McCollLaddAlgebra.sub b b :=
  ml_not_provable_sub_refl

/-- Non-derivability in `McCollLaddAlgebra` of negative identity
`∀ b, sub (compl b) (compl b)`: witnessed by `emptySubFullConjBool`. -/
theorem ml_not_provable_negative_identity :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      McCollLaddAlgebra.sub (McCollLaddAlgebra.compl b) (McCollLaddAlgebra.compl b) := by
  intro h
  exact @h Bool emptySubFullConjBool true

/-- Non-derivability in `McCollLaddAlgebra` of non-contradiction
`∀ b, ¬ conj b (compl b)`: witnessed by `emptySubFullConjBool`. -/
theorem ml_not_provable_non_contradiction :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      ¬ McCollLaddAlgebra.conj b (McCollLaddAlgebra.compl b) := by
  intro h
  exact @h Bool emptySubFullConjBool true trivial

/-- Non-derivability in `McCollLaddAlgebra` of the disjunctive excluded third law
`∀ b, conj b b ∨ conj (compl b) (compl b)`: witnessed at `1 : Fin 3` in `fin3TopConjAlgebra`. -/
theorem ml_not_provable_excluded_third :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      McCollLaddAlgebra.conj b b ∨
        McCollLaddAlgebra.conj (McCollLaddAlgebra.compl b) (McCollLaddAlgebra.compl b) := by
  intro h
  rcases @h (Fin 3) fin3TopConjAlgebra 1 with h1 | h1
  · rcases h1 with ⟨h1l, _⟩
    revert h1l
    decide
  · rcases h1 with ⟨h1l, _⟩
    revert h1l
    decide

/-- Non-derivability in `McCollLaddAlgebra` of `∀ b, ¬ conj (compl b) (compl b)`: witnessed by
`emptySubFullConjBool`. -/
theorem ml_not_provable_not_conj_compl_self :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      ¬ McCollLaddAlgebra.conj (McCollLaddAlgebra.compl b) (McCollLaddAlgebra.compl b) := by
  intro h
  exact @h Bool emptySubFullConjBool true trivial

/-- Non-derivability in `McCollLaddAlgebra` of `∀ b, ¬ conj (compl b) b`: witnessed by
`emptySubFullConjBool`. -/
theorem ml_not_provable_not_conj_compl_right :
    ¬ ∀ (α : Type) [McCollLaddAlgebra α] (b : α),
      ¬ McCollLaddAlgebra.conj (McCollLaddAlgebra.compl b) b := by
  intro h
  exact @h Bool emptySubFullConjBool true trivial

end IndependenceAndNonDerivability

end Papers.arxiv_2308_12973
