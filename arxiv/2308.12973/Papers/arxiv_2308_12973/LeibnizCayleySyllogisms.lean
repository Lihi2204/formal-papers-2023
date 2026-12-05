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

public import PaperLib.Logic.ProofTheory.TermLogic.LeibnizCayley

/-!
# Categorical Syllogisms, Axiom Independence, and Non-Derivability in the Leibniz–Cayley System

This module formalizes Section 6 of Antonielly Garcia Rodrigues and Eduardo Mario Dias, *"Proofs of
valid categorical syllogisms in one diagrammatic and two symbolic axiomatic systems"*
(`arXiv:2308.12973v1`), under standard Lean axioms:

1. **Categorical representations and subalternation (Section 6.1)**:
   - `lcA`, `lcE`, `lcI`, `lcO`, `lcStar` on `TermLogic.LeibnizCayleyAlgebra` (and relational
     counterparts `lcRelA`, `lcRelE`, `lcRelI`, `lcRelO`, `lcRelStar` on
     `TermLogic.LeibnizCayleyRelAlgebra`) with `*_def` and `@[simp]` unfolding lemmas.
   - Subalternation with inhabited subject (`lc_subaltern_AI`, `lc_subaltern_EO`), the repaired
     transposed subalternation law (`lc_subaltern_EO_transposed`), and the explicit counterexample
     `lc_subaltern_EO_transposed_counterexample` on `Set Unit` at `b = ∅, c = ∅`.
2. **All 24 classic categorical syllogisms (Sections 6.2–6.3)**:
   - Minimal-axiom theorems `lcMin_barbara1` through `lcMin_calemos4` matching the exact axiom
     columns of Table 4 (`tab:LC_matrix`) over an arbitrary dyadic relation `rel`.
   - Relational specializations `lcRel_barbara1` through `lcRel_calemos4` over
     `TermLogic.LeibnizCayleyRelAlgebra`, and inequality specializations `lc_barbara1` through
     `lc_calemos4` over `TermLogic.LeibnizCayleyAlgebra`.
3. **Axiom independence and unprovable principles (Section 6.4)**:
   - Mutual independence of all five Leibniz–Cayley axioms (`lc1_independent` through
     `lc5_independent`) via explicit finite countermodels.
   - Non-derivability in `TermLogic.LeibnizCayleyAlgebra` of universal empty-product reduction
     from `E` (`lc_not_provable_mul_eq_empty_of_E`), complement involution
     (`lc_not_provable_involution`), non-contradiction (`lc_not_provable_noncontradiction`), and
     multiplicative idempotence (`lc_not_provable_idempotence`).

## Main declarations

- `Papers.arxiv_2308_12973.lcA`, `lcE`, `lcI`, `lcO`, `lcStar`, `lcRelA`, `lcRelE`, `lcRelI`,
  `lcRelO`, `lcRelStar`, `lc_subaltern_AI`, `lc_subaltern_EO`, `lc_subaltern_EO_transposed`,
  `lc_subaltern_EO_transposed_counterexample`.
- `Papers.arxiv_2308_12973.lcMin_barbara1` .. `lcMin_calemos4`,
  `Papers.arxiv_2308_12973.lcRel_barbara1` .. `lcRel_calemos4`,
  `Papers.arxiv_2308_12973.lc_barbara1` .. `lc_calemos4`.
- `Papers.arxiv_2308_12973.lc1_independent` .. `lc5_independent`,
  `Papers.arxiv_2308_12973.lc_not_provable_mul_eq_empty_of_E`,
  `Papers.arxiv_2308_12973.lc_not_provable_involution`,
  `Papers.arxiv_2308_12973.lc_not_provable_noncontradiction`,
  `Papers.arxiv_2308_12973.lc_not_provable_idempotence`.

## Source correspondence

- `arXiv:2308.12973v1`, Section 6.1: categorical forms `A`, `E`, `I`, `O`, `*` and subalternation.
- `arXiv:2308.12973v1`, Sections 6.2–6.3 and Table 4: axioms `(LC1)`–`(LC5)`, subject inhabitation
  `(LC6)`, and proofs of all 24 categorical syllogisms with minimal axiom dependencies.
- `arXiv:2308.12973v1`, Section 6.4: relational generalization of `≠`, non-derivability of
  `bc = ∅` from `bc' = b`, involution `(b')' = b`, non-contradiction `bb' = ∅`, and idempotence
  `bb = b`, together with independence of `(LC1)`–`(LC5)`.

## Formalization Notes

- In `arXiv:2308.12973v1`, Section 6.1 (p. 12), transposing the existential premise `b ≠ ∅` from
  `bc' = b, b ≠ ∅ ⊨ bc' ≠ ∅` is written as `bc' = b ⊨ b ≠ ∅ ∨ bc' ≠ ∅` instead of negating
  `b ≠ ∅` to `b = ∅`. For `b = ∅` and `c = ∅` in `Set Unit`, `lcE ∅ ∅` holds while
  `∅ ≠ empty ∨ lcO ∅ ∅` fails (`lc_subaltern_EO_transposed_counterexample`). The repaired statement
  is `lc_subaltern_EO_transposed : lcE b c → b = empty ∨ lcO b c`.
-/

@[expose] public section

namespace Papers.arxiv_2308_12973

open PaperLib
open TermLogic

/-! ### Section 6.1: LC Categorical Representations and Subalternation -/

section CategoricalForms

variable {α : Type*}

/-- Universal affirmative categorical proposition `A(b, c)` in a `LeibnizCayleyAlgebra`:
every `b` is `c`, expressed equationally as `mul b c = b`. -/
def lcA [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b c = b

/-- Universal negative categorical proposition `E(b, c)` in a `LeibnizCayleyAlgebra`:
no `b` is `c`, expressed equationally as `mul b (compl c) = b`. -/
def lcE [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) = b

/-- Particular affirmative categorical proposition `I(b, c)` in a `LeibnizCayleyAlgebra`:
at least one `b` is `c`, expressed as `mul b c ≠ empty`. -/
def lcI [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty

/-- Particular negative categorical proposition `O(b, c)` in a `LeibnizCayleyAlgebra`:
at least one `b` is not `c`, expressed as `mul b (compl c) ≠ empty`. -/
def lcO [LeibnizCayleyAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) ≠ LeibnizCayleyAlgebra.empty

/-- Existential import (inhabitation) assertion `*(b)` in a `LeibnizCayleyAlgebra`:
at least one `b` exists, expressed as `b ≠ empty`. -/
def lcStar [LeibnizCayleyAlgebra α] (b : α) : Prop :=
  b ≠ LeibnizCayleyAlgebra.empty

/-- Definitional expansion of `lcA`. -/
lemma lcA_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcA b c = (LeibnizCayleyAlgebra.mul b c = b) := rfl

/-- Definitional expansion of `lcE`. -/
lemma lcE_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcE b c = (LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) = b) := rfl

/-- Definitional expansion of `lcI`. -/
lemma lcI_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcI b c = (LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty) := rfl

/-- Definitional expansion of `lcO`. -/
lemma lcO_def [LeibnizCayleyAlgebra α] (b c : α) :
    lcO b c = (LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) ≠
      LeibnizCayleyAlgebra.empty) := rfl

/-- Definitional expansion of `lcStar`. -/
lemma lcStar_def [LeibnizCayleyAlgebra α] (b : α) :
    lcStar b = (b ≠ LeibnizCayleyAlgebra.empty) := rfl

/-- Equational characterization of `lcA`. -/
@[simp, grind =]
theorem lcA_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcA b c ↔ LeibnizCayleyAlgebra.mul b c = b := Iff.rfl

/-- Equational characterization of `lcE`. -/
@[simp, grind =]
theorem lcE_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcE b c ↔ LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) = b := Iff.rfl

/-- Inequality characterization of `lcI`. -/
@[simp, grind =]
theorem lcI_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcI b c ↔ LeibnizCayleyAlgebra.mul b c ≠ LeibnizCayleyAlgebra.empty := Iff.rfl

/-- Inequality characterization of `lcO`. -/
@[simp, grind =]
theorem lcO_iff [LeibnizCayleyAlgebra α] (b c : α) :
    lcO b c ↔ LeibnizCayleyAlgebra.mul b (LeibnizCayleyAlgebra.compl c) ≠
      LeibnizCayleyAlgebra.empty := Iff.rfl

/-- Inequality characterization of `lcStar`. -/
@[simp, grind =]
theorem lcStar_iff [LeibnizCayleyAlgebra α] (b : α) :
    lcStar b ↔ b ≠ LeibnizCayleyAlgebra.empty := Iff.rfl

/-- Universal affirmative categorical proposition `A(b, c)` in a `LeibnizCayleyRelAlgebra`:
`mul b c = b`. -/
def lcRelA [LeibnizCayleyRelAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyRelAlgebra.mul b c = b

/-- Universal negative categorical proposition `E(b, c)` in a `LeibnizCayleyRelAlgebra`:
`mul b (compl c) = b`. -/
def lcRelE [LeibnizCayleyRelAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c) = b

/-- Particular affirmative categorical proposition `I(b, c)` in a `LeibnizCayleyRelAlgebra`:
`rel (mul b c) empty`. -/
def lcRelI [LeibnizCayleyRelAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyRelAlgebra.rel (LeibnizCayleyRelAlgebra.mul b c) LeibnizCayleyRelAlgebra.empty

/-- Particular negative categorical proposition `O(b, c)` in a `LeibnizCayleyRelAlgebra`:
`rel (mul b (compl c)) empty`. -/
def lcRelO [LeibnizCayleyRelAlgebra α] (b c : α) : Prop :=
  LeibnizCayleyRelAlgebra.rel
    (LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c))
    LeibnizCayleyRelAlgebra.empty

/-- Relational inhabitation assertion `*(b)` in a `LeibnizCayleyRelAlgebra`: `rel b empty`. -/
def lcRelStar [LeibnizCayleyRelAlgebra α] (b : α) : Prop :=
  LeibnizCayleyRelAlgebra.rel b LeibnizCayleyRelAlgebra.empty

/-- Definitional expansion of `lcRelA`. -/
lemma lcRelA_def [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelA b c = (LeibnizCayleyRelAlgebra.mul b c = b) := rfl

/-- Definitional expansion of `lcRelE`. -/
lemma lcRelE_def [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelE b c = (LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c) = b) := rfl

/-- Definitional expansion of `lcRelI`. -/
lemma lcRelI_def [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelI b c = (LeibnizCayleyRelAlgebra.rel
      (LeibnizCayleyRelAlgebra.mul b c) LeibnizCayleyRelAlgebra.empty) := rfl

/-- Definitional expansion of `lcRelO`. -/
lemma lcRelO_def [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelO b c = (LeibnizCayleyRelAlgebra.rel
      (LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c))
      LeibnizCayleyRelAlgebra.empty) := rfl

/-- Definitional expansion of `lcRelStar`. -/
lemma lcRelStar_def [LeibnizCayleyRelAlgebra α] (b : α) :
    lcRelStar b = (LeibnizCayleyRelAlgebra.rel b LeibnizCayleyRelAlgebra.empty) := rfl

/-- Equational characterization of `lcRelA`. -/
@[simp, grind =]
theorem lcRelA_iff [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelA b c ↔ LeibnizCayleyRelAlgebra.mul b c = b := Iff.rfl

/-- Equational characterization of `lcRelE`. -/
@[simp, grind =]
theorem lcRelE_iff [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelE b c ↔ LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c) = b := Iff.rfl

/-- Relational characterization of `lcRelI`. -/
@[simp, grind =]
theorem lcRelI_iff [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelI b c ↔ LeibnizCayleyRelAlgebra.rel
      (LeibnizCayleyRelAlgebra.mul b c) LeibnizCayleyRelAlgebra.empty := Iff.rfl

/-- Relational characterization of `lcRelO`. -/
@[simp, grind =]
theorem lcRelO_iff [LeibnizCayleyRelAlgebra α] (b c : α) :
    lcRelO b c ↔ LeibnizCayleyRelAlgebra.rel
      (LeibnizCayleyRelAlgebra.mul b (LeibnizCayleyRelAlgebra.compl c))
      LeibnizCayleyRelAlgebra.empty := Iff.rfl

/-- Relational characterization of `lcRelStar`. -/
@[simp, grind =]
theorem lcRelStar_iff [LeibnizCayleyRelAlgebra α] (b : α) :
    lcRelStar b ↔ LeibnizCayleyRelAlgebra.rel b LeibnizCayleyRelAlgebra.empty := Iff.rfl

/-- Relational subalternation from `A` to `I` under inhabited subject:
if `lcRelA b c` and `lcRelStar b`, then `lcRelI b c`. -/
theorem lcRel_subaltern_AI [LeibnizCayleyRelAlgebra α] {b c : α}
    (hbc : lcRelA b c) (hb : lcRelStar b) : lcRelI b c :=
  LeibnizCayleyRelAlgebra.mul_rel_empty_of_mul_eq_self hbc hb

/-- Relational subalternation from `E` to `O` under inhabited subject:
if `lcRelE b c` and `lcRelStar b`, then `lcRelO b c`. -/
theorem lcRel_subaltern_EO [LeibnizCayleyRelAlgebra α] {b c : α}
    (hbc : lcRelE b c) (hb : lcRelStar b) : lcRelO b c :=
  LeibnizCayleyRelAlgebra.mul_compl_rel_empty_of_mul_compl_eq_self hbc hb

/-- Subalternation from `A` to `I` with inhabited subject:
if `lcA b c` and `lcStar b`, then `lcI b c`. -/
theorem lc_subaltern_AI [LeibnizCayleyAlgebra α] {b c : α}
    (hbc : lcA b c) (hb : lcStar b) : lcI b c :=
  LeibnizCayleyAlgebra.mul_ne_empty_of_mul_eq_self hbc hb

/-- Subalternation from `E` to `O` with inhabited subject:
if `lcE b c` and `lcStar b`, then `lcO b c`. -/
theorem lc_subaltern_EO [LeibnizCayleyAlgebra α] {b c : α}
    (hbc : lcE b c) (hb : lcStar b) : lcO b c :=
  LeibnizCayleyAlgebra.mul_compl_ne_empty_of_mul_compl_eq_self hbc hb

/-- Repaired transposed subalternation law for universal negative propositions:
if `lcE b c`, then either `b = empty` or `lcO b c`. -/
theorem lc_subaltern_EO_transposed [LeibnizCayleyAlgebra α] {b c : α}
    (hbc : lcE b c) : b = LeibnizCayleyAlgebra.empty ∨ lcO b c :=
  LeibnizCayleyAlgebra.eq_empty_or_mul_compl_ne_empty hbc

/-- Explicit counterexample in `Set Unit` (with `b = ∅` and `c = ∅`) refuting the unnegated
transposed subalternation schema `lcE b c → b ≠ empty ∨ lcO b c`. -/
theorem lc_subaltern_EO_transposed_counterexample :
    ∃ b c : Set Unit, lcE b c ∧ ¬ (b ≠ LeibnizCayleyAlgebra.empty ∨ lcO b c) := by
  refine ⟨∅, ∅, ?_, ?_⟩ <;> simp

end CategoricalForms

/-! ### Sections 6.2–6.3: Minimal-Axiom Proofs of the 24 Categorical Syllogisms -/

section MinimalAxiomSyllogisms

/-- Minimal-axiom proof of **Barbara-1** (`sm = s`, `mp = m` `⊢` `sp = s`), using only
associativity `(LC2)`. -/
theorem lcMin_barbara1 {α : Type*} (mul : α → α → α)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    {s m p : α} (hsm : mul s m = s) (hmp : mul m p = m) : mul s p = s := by
  calc
    mul s p = mul (mul s m) p := by rw [hsm]
    _ = mul s (mul m p) := (h_assoc s m p).symm
    _ = mul s m := by rw [hmp]
    _ = s := hsm

/-- Minimal-axiom proof of **Barbari-1** (`sm = s`, `mp = m`, `s R ∅` `⊢` `sp = s ∧ sp R ∅`),
using only associativity `(LC2)`. -/
theorem lcMin_barbari1 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    {s m p : α} (hsm : mul s m = s) (hmp : mul m p = m) (hs : rel s empty) :
    mul s p = s ∧ rel (mul s p) empty := by
  have hsp : mul s p = s := lcMin_barbara1 mul h_assoc hsm hmp
  exact ⟨hsp, by rwa [hsp]⟩

/-- Minimal-axiom proof of **Celarent-1** (`sm = s`, `mp' = m` `⊢` `sp' = s`), using only
associativity `(LC2)`. -/
theorem lcMin_celarent1 {α : Type*} (mul : α → α → α) (compl : α → α)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    {s m p : α} (hsm : mul s m = s) (hmp : mul m (compl p) = m) : mul s (compl p) = s :=
  lcMin_barbara1 mul h_assoc hsm hmp

/-- Minimal-axiom proof of **Celaront-1** (`sm = s`, `mp' = m`, `s R ∅` `⊢` `sp' = s ∧ sp' R ∅`),
using only associativity `(LC2)`. -/
theorem lcMin_celaront1 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    {s m p : α} (hsm : mul s m = s) (hmp : mul m (compl p) = m) (hs : rel s empty) :
    mul s (compl p) = s ∧ rel (mul s (compl p)) empty :=
  lcMin_barbari1 mul empty rel h_assoc hsm hmp hs

/-- Minimal-axiom proof of **Camestres-2** (`sm' = s`, `pm = p` `⊢` `sp' = s`), using
associativity `(LC2)` and subsumption contraposition `(LC4)`. -/
theorem lcMin_camestres2 {α : Type*} (mul : α → α → α) (compl : α → α)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_contra : ∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c)
    {s m p : α} (hsm : mul s (compl m) = s) (hpm : mul p m = p) : mul s (compl p) = s :=
  lcMin_celarent1 mul compl h_assoc hsm ((h_contra p m).mp hpm)

/-- Minimal-axiom proof of **Camestros-2** (`sm' = s`, `pm = p`, `s R ∅` `⊢` `sp' = s ∧ sp' R ∅`),
using associativity `(LC2)` and subsumption contraposition `(LC4)`. -/
theorem lcMin_camestros2 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_contra : ∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c)
    {s m p : α} (hsm : mul s (compl m) = s) (hpm : mul p m = p) (hs : rel s empty) :
    mul s (compl p) = s ∧ rel (mul s (compl p)) empty := by
  have hsp : mul s (compl p) = s := lcMin_camestres2 mul compl h_assoc h_contra hsm hpm
  exact ⟨hsp, by rwa [hsp]⟩

/-- Minimal-axiom proof of **Bamalip-4** (`ms = m`, `pm = p`, `p R ∅` `⊢` `sp R ∅`), using
commutativity `(LC1)` and associativity `(LC2)`. -/
theorem lcMin_bamalip4 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    {s m p : α} (hms : mul m s = m) (hpm : mul p m = p) (hp : rel p empty) :
    rel (mul s p) empty := by
  have hps : mul p s = p := lcMin_barbara1 mul h_assoc hpm hms
  have hsp : mul s p = p := (h_comm s p).trans hps
  rwa [hsp]

/-- Minimal-axiom proof of **Darapti-3** (`ms = m`, `mp = m`, `m R ∅` `⊢` `sp R ∅`), using
associativity `(LC2)` and predicative inhabitation `(LC3)`. -/
theorem lcMin_darapti3 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : mul m s = m) (hmp : mul m p = m) (hm : rel m empty) :
    rel (mul s p) empty := by
  have hmsp : mul m (mul s p) = m := by
    calc
      mul m (mul s p) = mul (mul m s) p := h_assoc m s p
      _ = mul m p := by rw [hms]
      _ = m := hmp
  have hmsp' : rel (mul m (mul s p)) empty := by rwa [hmsp]
  exact h_rel hmsp'

/-- Minimal-axiom proof of **Felapton-3** (`ms = m`, `mp' = m`, `m R ∅` `⊢` `sp' R ∅`), using
associativity `(LC2)` and predicative inhabitation `(LC3)`. -/
theorem lcMin_felapton3 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : mul m s = m) (hmp : mul m (compl p) = m) (hm : rel m empty) :
    rel (mul s (compl p)) empty :=
  lcMin_darapti3 mul empty rel h_assoc h_rel hms hmp hm

/-- Minimal-axiom proof of **Disamis-3** (`ms = m`, `mp R ∅` `⊢` `sp R ∅`), using associativity
`(LC2)` and predicative inhabitation `(LC3)`. -/
theorem lcMin_disamis3 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : mul m s = m) (hmp : rel (mul m p) empty) :
    rel (mul s p) empty := by
  have h1 : rel (mul (mul m s) p) empty := by rwa [hms]
  have h2 : rel (mul m (mul s p)) empty := by rwa [h_assoc m s p]
  exact h_rel h2

/-- Minimal-axiom proof of **Bokardo-3** (`ms = m`, `mp' R ∅` `⊢` `sp' R ∅`), using associativity
`(LC2)` and predicative inhabitation `(LC3)`. -/
theorem lcMin_bokardo3 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : mul m s = m) (hmp : rel (mul m (compl p)) empty) :
    rel (mul s (compl p)) empty :=
  lcMin_disamis3 mul empty rel h_assoc h_rel hms hmp

/-- Minimal-axiom proof of **Darii-1** (`sm R ∅`, `mp = m` `⊢` `sp R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, and predicative inhabitation `(LC3)`. -/
theorem lcMin_darii1 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hsm : rel (mul s m) empty) (hmp : mul m p = m) :
    rel (mul s p) empty := by
  have h1 : rel (mul s (mul m p)) empty := by rwa [hmp]
  have h2 : rel (mul s (mul p m)) empty := by rwa [h_comm m p] at h1
  have h3 : rel (mul (mul s p) m) empty := by rwa [h_assoc s p m] at h2
  rw [h_comm (mul s p) m] at h3
  exact h_rel h3

/-- Minimal-axiom proof of **Ferio-1** (`sm R ∅`, `mp' = m` `⊢` `sp' R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, and predicative inhabitation `(LC3)`. -/
theorem lcMin_ferio1 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hsm : rel (mul s m) empty) (hmp : mul m (compl p) = m) :
    rel (mul s (compl p)) empty :=
  lcMin_darii1 mul empty rel h_comm h_assoc h_rel hsm hmp

/-- Minimal-axiom proof of **Baroko-2** (`sm' R ∅`, `pm = p` `⊢` `sp' R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, predicative inhabitation `(LC3)`, and subsumption contraposition
`(LC4)`. -/
theorem lcMin_baroko2 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    (h_contra : ∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c)
    {s m p : α} (hsm : rel (mul s (compl m)) empty) (hpm : mul p m = p) :
    rel (mul s (compl p)) empty :=
  lcMin_ferio1 mul compl empty rel h_comm h_assoc h_rel hsm ((h_contra p m).mp hpm)

/-- Minimal-axiom proof of **Dimatis-4** (`ms = m`, `pm R ∅` `⊢` `sp R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, and predicative inhabitation `(LC3)`. -/
theorem lcMin_dimatis4 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : mul m s = m) (hpm : rel (mul p m) empty) :
    rel (mul s p) empty := by
  have hmp : rel (mul m p) empty := by rwa [h_comm p m] at hpm
  exact lcMin_disamis3 mul empty rel h_assoc h_rel hms hmp

/-- Minimal-axiom proof of **Datisi-3** (`ms R ∅`, `mp = m` `⊢` `sp R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, and predicative inhabitation `(LC3)`. -/
theorem lcMin_datisi3 {α : Type*} (mul : α → α → α) (empty : α) (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : rel (mul m s) empty) (hmp : mul m p = m) :
    rel (mul s p) empty := by
  have h1 : rel (mul (mul m p) s) empty := by rwa [hmp]
  have h2 : rel (mul m (mul p s)) empty := by rwa [← h_assoc m p s] at h1
  have h3 : rel (mul p s) empty := h_rel h2
  rwa [h_comm p s] at h3

/-- Minimal-axiom proof of **Ferison-3** (`ms R ∅`, `mp' = m` `⊢` `sp' R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, and predicative inhabitation `(LC3)`. -/
theorem lcMin_ferison3 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    {s m p : α} (hms : rel (mul m s) empty) (hmp : mul m (compl p) = m) :
    rel (mul s (compl p)) empty :=
  lcMin_datisi3 mul empty rel h_comm h_assoc h_rel hms hmp

/-- Minimal-axiom proof of **Festino-2** (`sm R ∅`, `pm' = p` `⊢` `sp' R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, predicative inhabitation `(LC3)`, and disjointness conversion
`(LC5)`. -/
theorem lcMin_festino2 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hsm : rel (mul s m) empty) (hpm : mul p (compl m) = p) :
    rel (mul s (compl p)) empty :=
  lcMin_ferio1 mul compl empty rel h_comm h_assoc h_rel hsm ((h_conv p m).mp hpm)

/-- Minimal-axiom proof of **Fresison-4** (`ms R ∅`, `pm' = p` `⊢` `sp' R ∅`), using commutativity
`(LC1)`, associativity `(LC2)`, predicative inhabitation `(LC3)`, and disjointness conversion
`(LC5)`. -/
theorem lcMin_fresison4 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_comm : ∀ b c, mul b c = mul c b)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hms : rel (mul m s) empty) (hpm : mul p (compl m) = p) :
    rel (mul s (compl p)) empty :=
  lcMin_ferison3 mul compl empty rel h_comm h_assoc h_rel hms ((h_conv p m).mp hpm)

/-- Minimal-axiom proof of **Fesapo-4** (`ms = m`, `pm' = p`, `m R ∅` `⊢` `sp' R ∅`), using
associativity `(LC2)`, predicative inhabitation `(LC3)`, and disjointness conversion `(LC5)`. -/
theorem lcMin_fesapo4 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_rel : ∀ {b c}, rel (mul b c) empty → rel c empty)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hms : mul m s = m) (hpm : mul p (compl m) = p) (hm : rel m empty) :
    rel (mul s (compl p)) empty :=
  lcMin_felapton3 mul compl empty rel h_assoc h_rel hms ((h_conv p m).mp hpm) hm

/-- Minimal-axiom proof of **Cesare-2** (`sm = s`, `pm' = p` `⊢` `sp' = s`), using associativity
`(LC2)` and disjointness conversion `(LC5)`. -/
theorem lcMin_cesare2 {α : Type*} (mul : α → α → α) (compl : α → α)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hsm : mul s m = s) (hpm : mul p (compl m) = p) : mul s (compl p) = s :=
  lcMin_celarent1 mul compl h_assoc hsm ((h_conv p m).mp hpm)

/-- Minimal-axiom proof of **Cesaro-2** (`sm = s`, `pm' = p`, `s R ∅` `⊢` `sp' = s ∧ sp' R ∅`),
using associativity `(LC2)` and disjointness conversion `(LC5)`. -/
theorem lcMin_cesaro2 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hsm : mul s m = s) (hpm : mul p (compl m) = p) (hs : rel s empty) :
    mul s (compl p) = s ∧ rel (mul s (compl p)) empty := by
  have hsp : mul s (compl p) = s := lcMin_cesare2 mul compl h_assoc h_conv hsm hpm
  exact ⟨hsp, by rwa [hsp]⟩

/-- Minimal-axiom proof of **Calemes-4** (`ms' = m`, `pm = p` `⊢` `sp' = s`), using associativity
`(LC2)` and disjointness conversion `(LC5)`. -/
theorem lcMin_calemes4 {α : Type*} (mul : α → α → α) (compl : α → α)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hms : mul m (compl s) = m) (hpm : mul p m = p) : mul s (compl p) = s :=
  (h_conv p s).mp (lcMin_celarent1 mul compl h_assoc hpm hms)

/-- Minimal-axiom proof of **Calemos-4** (`ms' = m`, `pm = p`, `s R ∅` `⊢` `sp' = s ∧ sp' R ∅`),
using associativity `(LC2)` and disjointness conversion `(LC5)`. -/
theorem lcMin_calemos4 {α : Type*} (mul : α → α → α) (compl : α → α) (empty : α)
    (rel : α → α → Prop)
    (h_assoc : ∀ b c d, mul b (mul c d) = mul (mul b c) d)
    (h_conv : ∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c)
    {s m p : α} (hms : mul m (compl s) = m) (hpm : mul p m = p) (hs : rel s empty) :
    mul s (compl p) = s ∧ rel (mul s (compl p)) empty := by
  have hsp : mul s (compl p) = s := lcMin_calemes4 mul compl h_assoc h_conv hms hpm
  exact ⟨hsp, by rwa [hsp]⟩

end MinimalAxiomSyllogisms

/-! ### Sections 6.2–6.4(a): All 24 Categorical Syllogisms in `LeibnizCayleyRelAlgebra` -/

section RelSyllogisms

open LeibnizCayleyRelAlgebra

variable {α : Type*} [LeibnizCayleyRelAlgebra α]

/-- **Barbara-1** in `LeibnizCayleyRelAlgebra`: `lcRelA s m → lcRelA m p → lcRelA s p`. -/
theorem lcRel_barbara1 {s m p : α} (hsm : lcRelA s m) (hmp : lcRelA m p) : lcRelA s p :=
  lcMin_barbara1 mul mul_assoc hsm hmp

/-- **Barbari-1** in `LeibnizCayleyRelAlgebra`:
`lcRelA s m → lcRelA m p → lcRelStar s → lcRelA s p ∧ lcRelI s p`. -/
theorem lcRel_barbari1 {s m p : α} (hsm : lcRelA s m) (hmp : lcRelA m p) (hs : lcRelStar s) :
    lcRelA s p ∧ lcRelI s p :=
  lcMin_barbari1 mul empty rel mul_assoc hsm hmp hs

/-- **Celarent-1** in `LeibnizCayleyRelAlgebra`: `lcRelA s m → lcRelE m p → lcRelE s p`. -/
theorem lcRel_celarent1 {s m p : α} (hsm : lcRelA s m) (hmp : lcRelE m p) : lcRelE s p :=
  lcMin_celarent1 mul LeibnizCayleyRelAlgebra.compl mul_assoc hsm hmp

/-- **Celaront-1** in `LeibnizCayleyRelAlgebra`:
`lcRelA s m → lcRelE m p → lcRelStar s → lcRelE s p ∧ lcRelO s p`. -/
theorem lcRel_celaront1 {s m p : α} (hsm : lcRelA s m) (hmp : lcRelE m p) (hs : lcRelStar s) :
    lcRelE s p ∧ lcRelO s p :=
  lcMin_celaront1 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc hsm hmp hs

/-- **Camestres-2** in `LeibnizCayleyRelAlgebra`: `lcRelE s m → lcRelA p m → lcRelE s p`. -/
theorem lcRel_camestres2 {s m p : α} (hsm : lcRelE s m) (hpm : lcRelA p m) : lcRelE s p :=
  lcMin_camestres2 mul LeibnizCayleyRelAlgebra.compl mul_assoc mul_eq_self_iff_compl hsm hpm

/-- **Camestros-2** in `LeibnizCayleyRelAlgebra`:
`lcRelE s m → lcRelA p m → lcRelStar s → lcRelE s p ∧ lcRelO s p`. -/
theorem lcRel_camestros2 {s m p : α} (hsm : lcRelE s m) (hpm : lcRelA p m) (hs : lcRelStar s) :
    lcRelE s p ∧ lcRelO s p :=
  lcMin_camestros2 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc
    mul_eq_self_iff_compl hsm hpm hs

/-- **Bamalip-4** in `LeibnizCayleyRelAlgebra`:
`lcRelA m s → lcRelA p m → lcRelStar p → lcRelI s p`. -/
theorem lcRel_bamalip4 {s m p : α} (hms : lcRelA m s) (hpm : lcRelA p m) (hp : lcRelStar p) :
    lcRelI s p :=
  lcMin_bamalip4 mul empty rel mul_comm mul_assoc hms hpm hp

/-- **Darapti-3** in `LeibnizCayleyRelAlgebra`:
`lcRelA m s → lcRelA m p → lcRelStar m → lcRelI s p`. -/
theorem lcRel_darapti3 {s m p : α} (hms : lcRelA m s) (hmp : lcRelA m p) (hm : lcRelStar m) :
    lcRelI s p :=
  lcMin_darapti3 mul empty rel mul_assoc mul_rel_right hms hmp hm

/-- **Felapton-3** in `LeibnizCayleyRelAlgebra`:
`lcRelA m s → lcRelE m p → lcRelStar m → lcRelO s p`. -/
theorem lcRel_felapton3 {s m p : α} (hms : lcRelA m s) (hmp : lcRelE m p) (hm : lcRelStar m) :
    lcRelO s p :=
  lcMin_felapton3 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc mul_rel_right hms hmp hm

/-- **Disamis-3** in `LeibnizCayleyRelAlgebra`: `lcRelA m s → lcRelI m p → lcRelI s p`. -/
theorem lcRel_disamis3 {s m p : α} (hms : lcRelA m s) (hmp : lcRelI m p) : lcRelI s p :=
  lcMin_disamis3 mul empty rel mul_assoc mul_rel_right hms hmp

/-- **Bokardo-3** in `LeibnizCayleyRelAlgebra`: `lcRelA m s → lcRelO m p → lcRelO s p`. -/
theorem lcRel_bokardo3 {s m p : α} (hms : lcRelA m s) (hmp : lcRelO m p) : lcRelO s p :=
  lcMin_bokardo3 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc mul_rel_right hms hmp

/-- **Darii-1** in `LeibnizCayleyRelAlgebra`: `lcRelI s m → lcRelA m p → lcRelI s p`. -/
theorem lcRel_darii1 {s m p : α} (hsm : lcRelI s m) (hmp : lcRelA m p) : lcRelI s p :=
  lcMin_darii1 mul empty rel mul_comm mul_assoc mul_rel_right hsm hmp

/-- **Ferio-1** in `LeibnizCayleyRelAlgebra`: `lcRelI s m → lcRelE m p → lcRelO s p`. -/
theorem lcRel_ferio1 {s m p : α} (hsm : lcRelI s m) (hmp : lcRelE m p) : lcRelO s p :=
  lcMin_ferio1 mul LeibnizCayleyRelAlgebra.compl empty rel mul_comm mul_assoc
    mul_rel_right hsm hmp

/-- **Baroko-2** in `LeibnizCayleyRelAlgebra`: `lcRelO s m → lcRelA p m → lcRelO s p`. -/
theorem lcRel_baroko2 {s m p : α} (hsm : lcRelO s m) (hpm : lcRelA p m) : lcRelO s p :=
  lcMin_baroko2 mul LeibnizCayleyRelAlgebra.compl empty rel mul_comm mul_assoc
    mul_rel_right mul_eq_self_iff_compl hsm hpm

/-- **Dimatis-4** in `LeibnizCayleyRelAlgebra`: `lcRelA m s → lcRelI p m → lcRelI s p`. -/
theorem lcRel_dimatis4 {s m p : α} (hms : lcRelA m s) (hpm : lcRelI p m) : lcRelI s p :=
  lcMin_dimatis4 mul empty rel mul_comm mul_assoc mul_rel_right hms hpm

/-- **Datisi-3** in `LeibnizCayleyRelAlgebra`: `lcRelI m s → lcRelA m p → lcRelI s p`. -/
theorem lcRel_datisi3 {s m p : α} (hms : lcRelI m s) (hmp : lcRelA m p) : lcRelI s p :=
  lcMin_datisi3 mul empty rel mul_comm mul_assoc mul_rel_right hms hmp

/-- **Ferison-3** in `LeibnizCayleyRelAlgebra`: `lcRelI m s → lcRelE m p → lcRelO s p`. -/
theorem lcRel_ferison3 {s m p : α} (hms : lcRelI m s) (hmp : lcRelE m p) : lcRelO s p :=
  lcMin_ferison3 mul LeibnizCayleyRelAlgebra.compl empty rel mul_comm mul_assoc
    mul_rel_right hms hmp

/-- **Festino-2** in `LeibnizCayleyRelAlgebra`: `lcRelI s m → lcRelE p m → lcRelO s p`. -/
theorem lcRel_festino2 {s m p : α} (hsm : lcRelI s m) (hpm : lcRelE p m) : lcRelO s p :=
  lcMin_festino2 mul LeibnizCayleyRelAlgebra.compl empty rel mul_comm mul_assoc
    mul_rel_right mul_compl_eq_self_iff hsm hpm

/-- **Fresison-4** in `LeibnizCayleyRelAlgebra`: `lcRelI m s → lcRelE p m → lcRelO s p`. -/
theorem lcRel_fresison4 {s m p : α} (hms : lcRelI m s) (hpm : lcRelE p m) : lcRelO s p :=
  lcMin_fresison4 mul LeibnizCayleyRelAlgebra.compl empty rel mul_comm mul_assoc
    mul_rel_right mul_compl_eq_self_iff hms hpm

/-- **Fesapo-4** in `LeibnizCayleyRelAlgebra`:
`lcRelA m s → lcRelE p m → lcRelStar m → lcRelO s p`. -/
theorem lcRel_fesapo4 {s m p : α} (hms : lcRelA m s) (hpm : lcRelE p m) (hm : lcRelStar m) :
    lcRelO s p :=
  lcMin_fesapo4 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc mul_rel_right
    mul_compl_eq_self_iff hms hpm hm

/-- **Cesare-2** in `LeibnizCayleyRelAlgebra`: `lcRelA s m → lcRelE p m → lcRelE s p`. -/
theorem lcRel_cesare2 {s m p : α} (hsm : lcRelA s m) (hpm : lcRelE p m) : lcRelE s p :=
  lcMin_cesare2 mul LeibnizCayleyRelAlgebra.compl mul_assoc mul_compl_eq_self_iff hsm hpm

/-- **Cesaro-2** in `LeibnizCayleyRelAlgebra`:
`lcRelA s m → lcRelE p m → lcRelStar s → lcRelE s p ∧ lcRelO s p`. -/
theorem lcRel_cesaro2 {s m p : α} (hsm : lcRelA s m) (hpm : lcRelE p m) (hs : lcRelStar s) :
    lcRelE s p ∧ lcRelO s p :=
  lcMin_cesaro2 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc
    mul_compl_eq_self_iff hsm hpm hs

/-- **Calemes-4** in `LeibnizCayleyRelAlgebra`: `lcRelE m s → lcRelA p m → lcRelE s p`. -/
theorem lcRel_calemes4 {s m p : α} (hms : lcRelE m s) (hpm : lcRelA p m) : lcRelE s p :=
  lcMin_calemes4 mul LeibnizCayleyRelAlgebra.compl mul_assoc mul_compl_eq_self_iff hms hpm

/-- **Calemos-4** in `LeibnizCayleyRelAlgebra`:
`lcRelE m s → lcRelA p m → lcRelStar s → lcRelE s p ∧ lcRelO s p`. -/
theorem lcRel_calemos4 {s m p : α} (hms : lcRelE m s) (hpm : lcRelA p m) (hs : lcRelStar s) :
    lcRelE s p ∧ lcRelO s p :=
  lcMin_calemos4 mul LeibnizCayleyRelAlgebra.compl empty rel mul_assoc
    mul_compl_eq_self_iff hms hpm hs

end RelSyllogisms

/-! ### Sections 6.2–6.3: All 24 Categorical Syllogisms in `LeibnizCayleyAlgebra` -/

section LCSyllogisms

open LeibnizCayleyAlgebra

variable {α : Type*} [LeibnizCayleyAlgebra α]

/-- **Barbara-1** in `LeibnizCayleyAlgebra`: `lcA s m → lcA m p → lcA s p`. -/
theorem lc_barbara1 {s m p : α} (hsm : lcA s m) (hmp : lcA m p) : lcA s p :=
  @lcRel_barbara1 α toLeibnizCayleyRelAlgebra s m p hsm hmp

/-- **Barbari-1** in `LeibnizCayleyAlgebra`:
`lcA s m → lcA m p → lcStar s → lcA s p ∧ lcI s p`. -/
theorem lc_barbari1 {s m p : α} (hsm : lcA s m) (hmp : lcA m p) (hs : lcStar s) :
    lcA s p ∧ lcI s p :=
  @lcRel_barbari1 α toLeibnizCayleyRelAlgebra s m p hsm hmp hs

/-- **Celarent-1** in `LeibnizCayleyAlgebra`: `lcA s m → lcE m p → lcE s p`. -/
theorem lc_celarent1 {s m p : α} (hsm : lcA s m) (hmp : lcE m p) : lcE s p :=
  @lcRel_celarent1 α toLeibnizCayleyRelAlgebra s m p hsm hmp

/-- **Celaront-1** in `LeibnizCayleyAlgebra`:
`lcA s m → lcE m p → lcStar s → lcE s p ∧ lcO s p`. -/
theorem lc_celaront1 {s m p : α} (hsm : lcA s m) (hmp : lcE m p) (hs : lcStar s) :
    lcE s p ∧ lcO s p :=
  @lcRel_celaront1 α toLeibnizCayleyRelAlgebra s m p hsm hmp hs

/-- **Camestres-2** in `LeibnizCayleyAlgebra`: `lcE s m → lcA p m → lcE s p`. -/
theorem lc_camestres2 {s m p : α} (hsm : lcE s m) (hpm : lcA p m) : lcE s p :=
  @lcRel_camestres2 α toLeibnizCayleyRelAlgebra s m p hsm hpm

/-- **Camestros-2** in `LeibnizCayleyAlgebra`:
`lcE s m → lcA p m → lcStar s → lcE s p ∧ lcO s p`. -/
theorem lc_camestros2 {s m p : α} (hsm : lcE s m) (hpm : lcA p m) (hs : lcStar s) :
    lcE s p ∧ lcO s p :=
  @lcRel_camestros2 α toLeibnizCayleyRelAlgebra s m p hsm hpm hs

/-- **Bamalip-4** in `LeibnizCayleyAlgebra`: `lcA m s → lcA p m → lcStar p → lcI s p`. -/
theorem lc_bamalip4 {s m p : α} (hms : lcA m s) (hpm : lcA p m) (hp : lcStar p) : lcI s p :=
  @lcRel_bamalip4 α toLeibnizCayleyRelAlgebra s m p hms hpm hp

/-- **Darapti-3** in `LeibnizCayleyAlgebra`: `lcA m s → lcA m p → lcStar m → lcI s p`. -/
theorem lc_darapti3 {s m p : α} (hms : lcA m s) (hmp : lcA m p) (hm : lcStar m) : lcI s p :=
  @lcRel_darapti3 α toLeibnizCayleyRelAlgebra s m p hms hmp hm

/-- **Felapton-3** in `LeibnizCayleyAlgebra`: `lcA m s → lcE m p → lcStar m → lcO s p`. -/
theorem lc_felapton3 {s m p : α} (hms : lcA m s) (hmp : lcE m p) (hm : lcStar m) : lcO s p :=
  @lcRel_felapton3 α toLeibnizCayleyRelAlgebra s m p hms hmp hm

/-- **Disamis-3** in `LeibnizCayleyAlgebra`: `lcA m s → lcI m p → lcI s p`. -/
theorem lc_disamis3 {s m p : α} (hms : lcA m s) (hmp : lcI m p) : lcI s p :=
  @lcRel_disamis3 α toLeibnizCayleyRelAlgebra s m p hms hmp

/-- **Bokardo-3** in `LeibnizCayleyAlgebra`: `lcA m s → lcO m p → lcO s p`. -/
theorem lc_bokardo3 {s m p : α} (hms : lcA m s) (hmp : lcO m p) : lcO s p :=
  @lcRel_bokardo3 α toLeibnizCayleyRelAlgebra s m p hms hmp

/-- **Darii-1** in `LeibnizCayleyAlgebra`: `lcI s m → lcA m p → lcI s p`. -/
theorem lc_darii1 {s m p : α} (hsm : lcI s m) (hmp : lcA m p) : lcI s p :=
  @lcRel_darii1 α toLeibnizCayleyRelAlgebra s m p hsm hmp

/-- **Ferio-1** in `LeibnizCayleyAlgebra`: `lcI s m → lcE m p → lcO s p`. -/
theorem lc_ferio1 {s m p : α} (hsm : lcI s m) (hmp : lcE m p) : lcO s p :=
  @lcRel_ferio1 α toLeibnizCayleyRelAlgebra s m p hsm hmp

/-- **Baroko-2** in `LeibnizCayleyAlgebra`: `lcO s m → lcA p m → lcO s p`. -/
theorem lc_baroko2 {s m p : α} (hsm : lcO s m) (hpm : lcA p m) : lcO s p :=
  @lcRel_baroko2 α toLeibnizCayleyRelAlgebra s m p hsm hpm

/-- **Dimatis-4** in `LeibnizCayleyAlgebra`: `lcA m s → lcI p m → lcI s p`. -/
theorem lc_dimatis4 {s m p : α} (hms : lcA m s) (hpm : lcI p m) : lcI s p :=
  @lcRel_dimatis4 α toLeibnizCayleyRelAlgebra s m p hms hpm

/-- **Datisi-3** in `LeibnizCayleyAlgebra`: `lcI m s → lcA m p → lcI s p`. -/
theorem lc_datisi3 {s m p : α} (hms : lcI m s) (hmp : lcA m p) : lcI s p :=
  @lcRel_datisi3 α toLeibnizCayleyRelAlgebra s m p hms hmp

/-- **Ferison-3** in `LeibnizCayleyAlgebra`: `lcI m s → lcE m p → lcO s p`. -/
theorem lc_ferison3 {s m p : α} (hms : lcI m s) (hmp : lcE m p) : lcO s p :=
  @lcRel_ferison3 α toLeibnizCayleyRelAlgebra s m p hms hmp

/-- **Festino-2** in `LeibnizCayleyAlgebra`: `lcI s m → lcE p m → lcO s p`. -/
theorem lc_festino2 {s m p : α} (hsm : lcI s m) (hpm : lcE p m) : lcO s p :=
  @lcRel_festino2 α toLeibnizCayleyRelAlgebra s m p hsm hpm

/-- **Fresison-4** in `LeibnizCayleyAlgebra`: `lcI m s → lcE p m → lcO s p`. -/
theorem lc_fresison4 {s m p : α} (hms : lcI m s) (hpm : lcE p m) : lcO s p :=
  @lcRel_fresison4 α toLeibnizCayleyRelAlgebra s m p hms hpm

/-- **Fesapo-4** in `LeibnizCayleyAlgebra`: `lcA m s → lcE p m → lcStar m → lcO s p`. -/
theorem lc_fesapo4 {s m p : α} (hms : lcA m s) (hpm : lcE p m) (hm : lcStar m) : lcO s p :=
  @lcRel_fesapo4 α toLeibnizCayleyRelAlgebra s m p hms hpm hm

/-- **Cesare-2** in `LeibnizCayleyAlgebra`: `lcA s m → lcE p m → lcE s p`. -/
theorem lc_cesare2 {s m p : α} (hsm : lcA s m) (hpm : lcE p m) : lcE s p :=
  @lcRel_cesare2 α toLeibnizCayleyRelAlgebra s m p hsm hpm

/-- **Cesaro-2** in `LeibnizCayleyAlgebra`:
`lcA s m → lcE p m → lcStar s → lcE s p ∧ lcO s p`. -/
theorem lc_cesaro2 {s m p : α} (hsm : lcA s m) (hpm : lcE p m) (hs : lcStar s) :
    lcE s p ∧ lcO s p :=
  @lcRel_cesaro2 α toLeibnizCayleyRelAlgebra s m p hsm hpm hs

/-- **Calemes-4** in `LeibnizCayleyAlgebra`: `lcE m s → lcA p m → lcE s p`. -/
theorem lc_calemes4 {s m p : α} (hms : lcE m s) (hpm : lcA p m) : lcE s p :=
  @lcRel_calemes4 α toLeibnizCayleyRelAlgebra s m p hms hpm

/-- **Calemos-4** in `LeibnizCayleyAlgebra`:
`lcE m s → lcA p m → lcStar s → lcE s p ∧ lcO s p`. -/
theorem lc_calemos4 {s m p : α} (hms : lcE m s) (hpm : lcA p m) (hs : lcStar s) :
    lcE s p ∧ lcO s p :=
  @lcRel_calemos4 α toLeibnizCayleyRelAlgebra s m p hms hpm hs

end LCSyllogisms

/-! ### Section 6.4: Independence of the Five LC Axioms and Non-Derivability Witnesses -/

section IndependenceAndNonDerivability

private def fin5AssocFailMul (b c : Fin 5) : Fin 5 :=
  if b = 0 ∨ c = 0 then 0
  else if b = 4 then c
  else if c = 4 then b
  else if b = c then b
  else if (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) then 3
  else if (b = 2 ∧ c = 3) ∨ (b = 3 ∧ c = 2) then 1
  else 2

private def fin5AssocFailCompl (b : Fin 5) : Fin 5 :=
  if b = 0 then 4 else if b = 4 then 0 else b

private def fin5ConvFailMul (b c : Fin 5) : Fin 5 :=
  if b = 0 ∨ c = 0 then 0
  else if b = 4 then c
  else if c = 4 then b
  else if b = c then b
  else 0

private def fin5ConvFailCompl (b : Fin 5) : Fin 5 :=
  if b = 0 then 4
  else if b = 4 then 0
  else if b = 1 then 2
  else if b = 2 then 3
  else 1

/-- Independence of `(LC1)` (commutativity): witnessed on `Fin 2` by right projection
`mul b c = c`, complement `b ↦ 1 - b`, and `empty = 0`, which satisfies `(LC2)`–`(LC5)` while
`mul 0 1 = 1 ≠ 0 = mul 1 0`. -/
theorem lc1_independent :
    ∃ (α : Type) (mul : α → α → α) (compl : α → α) (empty : α),
      ¬ (∀ b c, mul b c = mul c b) ∧
      (∀ b c d, mul b (mul c d) = mul (mul b c) d) ∧
      (∀ b c, mul b c ≠ empty → c ≠ empty) ∧
      (∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c) ∧
      (∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c) := by
  refine ⟨Fin 2, fun (b c : Fin 2) ↦ c, fun (b : Fin 2) ↦ 1 - b, (0 : Fin 2), ?_⟩
  decide

/-- Independence of `(LC2)` (associativity): witnessed on `Fin 5` by the non-associative diamond
multiplication `fin5AssocFailMul`, involution `fin5AssocFailCompl`, and `empty = 0`, which
satisfies `(LC1)` and `(LC3)`–`(LC5)` while `mul 1 (mul 2 3) = 1 ≠ 3 = mul (mul 1 2) 3`. -/
theorem lc2_independent :
    ∃ (α : Type) (mul : α → α → α) (compl : α → α) (empty : α),
      (∀ b c, mul b c = mul c b) ∧
      ¬ (∀ b c d, mul b (mul c d) = mul (mul b c) d) ∧
      (∀ b c, mul b c ≠ empty → c ≠ empty) ∧
      (∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c) ∧
      (∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c) := by
  refine ⟨Fin 5, fin5AssocFailMul, fin5AssocFailCompl, (0 : Fin 5), ?_⟩
  decide

/-- Independence of `(LC3)` (predicative inhabitation): witnessed on `Fin 2` by `mul = max`,
complement `b ↦ 1 - b`, and `empty = 0`, which satisfies `(LC1)`, `(LC2)`, `(LC4)`, `(LC5)` while
`mul 1 0 = 1 ≠ 0`. -/
theorem lc3_independent :
    ∃ (α : Type) (mul : α → α → α) (compl : α → α) (empty : α),
      (∀ b c, mul b c = mul c b) ∧
      (∀ b c d, mul b (mul c d) = mul (mul b c) d) ∧
      ¬ (∀ b c, mul b c ≠ empty → c ≠ empty) ∧
      (∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c) ∧
      (∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c) := by
  refine ⟨Fin 2, max, fun (b : Fin 2) ↦ 1 - b, (0 : Fin 2), ?_⟩
  decide

/-- Independence of `(LC4)` (subsumption contraposition): witnessed on `Fin 2` by `mul = min`,
constant complement `b ↦ 1`, and `empty = 0`, which satisfies `(LC1)`–`(LC3)` and `(LC5)` while
`mul 1 0 ≠ 1` yet `mul (compl 0) (compl 1) = compl 0`. -/
theorem lc4_independent :
    ∃ (α : Type) (mul : α → α → α) (compl : α → α) (empty : α),
      (∀ b c, mul b c = mul c b) ∧
      (∀ b c d, mul b (mul c d) = mul (mul b c) d) ∧
      (∀ b c, mul b c ≠ empty → c ≠ empty) ∧
      ¬ (∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c) ∧
      (∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c) := by
  refine ⟨Fin 2, min, fun (b : Fin 2) ↦ (1 : Fin 2), (0 : Fin 2), ?_⟩
  decide

/-- Independence of `(LC5)` (disjointness conversion): witnessed on `Fin 5` (the minimal finite
countermodel) by the diamond meet `fin5ConvFailMul`, the non-involutive order anti-automorphism
`fin5ConvFailCompl`, and `empty = 0`, which satisfies `(LC1)`–`(LC4)` while
`mul 1 (compl 3) = 1` yet `mul 3 (compl 1) = 0 ≠ 3`. -/
theorem lc5_independent :
    ∃ (α : Type) (mul : α → α → α) (compl : α → α) (empty : α),
      (∀ b c, mul b c = mul c b) ∧
      (∀ b c d, mul b (mul c d) = mul (mul b c) d) ∧
      (∀ b c, mul b c ≠ empty → c ≠ empty) ∧
      (∀ b c, mul b c = b ↔ mul (compl c) (compl b) = compl c) ∧
      ¬ (∀ b c, mul b (compl c) = b ↔ mul c (compl b) = c) := by
  refine ⟨Fin 5, fin5ConvFailMul, fin5ConvFailCompl, (0 : Fin 5), ?_⟩
  decide

@[instance_reducible]
private def fin3ChainAlgebra : LeibnizCayleyAlgebra (Fin 3) where
  mul := min
  compl b := 2 - b
  empty := 0
  mul_comm := by decide
  mul_assoc := by decide
  mul_ne_empty_right := by decide
  mul_eq_self_iff_compl := by decide
  mul_compl_eq_self_iff := by decide

/-- Non-derivability of empty-product reduction from `E` (`bc' = b ⊬ bc = empty`): in the
three-element chain De Morgan algebra `fin3ChainAlgebra` on `Fin 3`, `lcE 1 1` holds (`min 1 1 = 1`)
while `mul 1 1 = 1 ≠ 0`. -/
theorem lc_not_provable_mul_eq_empty_of_E :
    ∃ (α : Type) (L : LeibnizCayleyAlgebra α) (b c : α),
      @lcE α L b c ∧
      @LeibnizCayleyAlgebra.mul α L b c ≠ @LeibnizCayleyAlgebra.empty α L := by
  refine ⟨Fin 3, fin3ChainAlgebra, 1, 1, ?_⟩
  dsimp [lcE, fin3ChainAlgebra]
  decide

/-- Non-derivability of complement involution (`(b')' = b`) in `LeibnizCayleyAlgebra`: witnessed by
`TermLogic.exists_nonIdempotent_leibnizCayleyAlgebra`. -/
theorem lc_not_provable_involution :
    ∃ (α : Type) (L : LeibnizCayleyAlgebra α) (b : α),
      @LeibnizCayleyAlgebra.compl α L (@LeibnizCayleyAlgebra.compl α L b) ≠ b := by
  rcases exists_nonIdempotent_leibnizCayleyAlgebra with ⟨L, _, b, hb⟩
  exact ⟨Option ℕ, L, b, hb⟩

/-- Non-derivability of non-contradiction (`b * b' = empty`) in `LeibnizCayleyAlgebra`: in
`fin3ChainAlgebra` on `Fin 3`, `mul 1 (compl 1) = min 1 1 = 1 ≠ 0`. -/
theorem lc_not_provable_noncontradiction :
    ∃ (α : Type) (L : LeibnizCayleyAlgebra α) (b : α),
      @LeibnizCayleyAlgebra.mul α L b (@LeibnizCayleyAlgebra.compl α L b) ≠
        @LeibnizCayleyAlgebra.empty α L := by
  refine ⟨Fin 3, fin3ChainAlgebra, 1, ?_⟩
  dsimp [fin3ChainAlgebra]
  decide

/-- Non-derivability of multiplicative idempotence (`b * b = b`) in `LeibnizCayleyAlgebra`:
witnessed by `TermLogic.exists_nonIdempotent_leibnizCayleyAlgebra`. -/
theorem lc_not_provable_idempotence :
    ∃ (α : Type) (L : LeibnizCayleyAlgebra α) (b : α),
      @LeibnizCayleyAlgebra.mul α L b b ≠ b := by
  rcases exists_nonIdempotent_leibnizCayleyAlgebra with ⟨L, ⟨b, hb⟩, _⟩
  exact ⟨Option ℕ, L, b, hb⟩

end IndependenceAndNonDerivability

end Papers.arxiv_2308_12973
