module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander and Arthur Paul
   Pedersen, "Strengthening Consistency Results in Modal Logic", arXiv:2307.05053 (v1),
   https://arxiv.org/abs/2307.05053v1 (EPTCS 379, 2023, pp. 4-15, DOI: 10.4204/EPTCS.379.4).
   Original paper copyright (c) 2023 S.A. Alexander & A.P. Pedersen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Lattice.Bounded

import PaperLib.Logic.ProofTheory.HilbertCompleteness
import Mathlib.Data.Finset.Dedup

/-!
# Propositional Base Epistemic Logic and Simulated Necessitation

Syntax, epistemic model semantics, entailment, validity, compactness, consistency, closedness
under knowledge, modal schemas, and simulated necessitation for propositional base logic over an
arbitrary type of propositional atoms `α : Type u`, formalized under standard Lean axioms.

## Main declarations

- `EpistemicFormula`, `EpistemicFormula.iff`, `EpistemicFormula.impChain`,
  `EpistemicFormula.iterKnow`, `EpistemicFormula.IsBasic`.
- `EpistemicModel`, `EpistemicModel.equivFun`, `EpistemicModel.ofAtomAndKnow`,
  `EpistemicModel.equivProd`, `EpistemicModel.Satisfies`, `EpistemicModel.SatisfiesTheory`.
- `EpistemicFormula.Entails`, `EpistemicFormula.Valid`,
  `EpistemicFormula.valid_know_or_neg_know`, `EpistemicFormula.not_valid_know_or_neg`,
  `EpistemicFormula.entails_iff_exists_impChain_valid`,
  `EpistemicFormula.entails_iff_exists_fin_impChain_valid`,
  `EpistemicFormula.entails_iff_exists_finset_subset`.
- `EpistemicFormula.IsConsistent`, `EpistemicFormula.IsClosed`, `EpistemicFormula.knowClosure`,
  `EpistemicFormula.schemaV`, `EpistemicFormula.schemaK`, `EpistemicFormula.schemaT`,
  `EpistemicFormula.schemaKK`, `EpistemicFormula.schema5`,
  `EpistemicFormula.entails_know_of_isClosed`.

## Source correspondence

Corresponds to Section 2, the schema $\mathbf{5}$ definition in
Section 6, and Appendix A of `main.tex`
(`arXiv:2307.05053v1`):

- Section 2: `EpistemicFormula`, `EpistemicFormula.iff`,
  `EpistemicFormula.impChain`, `EpistemicFormula.IsBasic`.
- Section 2 (models and satisfaction): `EpistemicModel`, `EpistemicModel.equivFun`,
  `EpistemicModel.ofAtomAndKnow`, `EpistemicModel.equivProd`, `EpistemicModel.Satisfies`,
  `EpistemicModel.satisfies_of_isBasic`, `EpistemicModel.SatisfiesTheory`.
- Section 2 (`\label{validitydefn}` and observation): `EpistemicFormula.Entails`,
  `EpistemicFormula.Valid`, `EpistemicFormula.valid_know_or_neg_know`,
  `EpistemicFormula.not_valid_know_or_neg`.
- Section 2: `EpistemicFormula.entails_iff_exists_impChain_valid`,
  `EpistemicFormula.entails_iff_exists_fin_impChain_valid`,
  `EpistemicFormula.entails_iff_exists_finset_subset`.
- Section 2 (consistency, closedness, schemas) and Section 6 (schema $\mathbf{5}$):
  `EpistemicFormula.IsConsistent`, `EpistemicFormula.IsClosed`, `EpistemicFormula.knowClosure`,
  `EpistemicFormula.schemaV`, `EpistemicFormula.schemaK`, `EpistemicFormula.schemaT`,
  `EpistemicFormula.schemaKK`, `EpistemicFormula.schema5`.
- Appendix A (iterated knowledge operator): `EpistemicFormula.iterKnow`.
- Section 2 and Appendix A: `EpistemicFormula.entails_know_of_isClosed`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2307_05053

/-! ### Epistemic Formulas and Derived Connectives -/

/-- Formulas of propositional base epistemic logic over atomic propositions `α : Type u`. -/
inductive EpistemicFormula (α : Type u) : Type u
  /-- Propositional atom $p$. -/
  | atom (p : α) : EpistemicFormula α
  /-- Negation $\neg \varphi$. -/
  | neg (φ : EpistemicFormula α) : EpistemicFormula α
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : EpistemicFormula α) : EpistemicFormula α
  /-- Disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : EpistemicFormula α) : EpistemicFormula α
  /-- Conditional $\varphi \rightarrow \psi$. -/
  | imp (φ ψ : EpistemicFormula α) : EpistemicFormula α
  /-- Epistemic knowledge modality $\mathrm{K}(\varphi)$. -/
  | know (φ : EpistemicFormula α) : EpistemicFormula α
  deriving DecidableEq

namespace EpistemicFormula

variable {α : Type u}

/-- Biconditional abbreviation $\varphi \leftrightarrow \psi \coloneqq
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : EpistemicFormula α) : EpistemicFormula α := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `EpistemicFormula.iff`. -/
lemma iff_def (φ ψ : EpistemicFormula α) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Injectivity of `EpistemicFormula.iff` in both arguments. -/
@[simp, grind =] theorem iff_inj {φ₁ ψ₁ φ₂ ψ₂ : EpistemicFormula α} :
    φ₁.iff ψ₁ = φ₂.iff ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- Right-nested chain of implications $\psi_1 \to \dots \to \psi_n \to \varphi$. -/
def impChain : List (EpistemicFormula α) → EpistemicFormula α → EpistemicFormula α
  | [], φ => φ
  | ψ :: l, φ => ψ.imp (impChain l φ)

/-- Definitional expansion of `EpistemicFormula.impChain` by cases on the antecedent list. -/
lemma impChain_def (l : List (EpistemicFormula α)) (φ : EpistemicFormula α) :
    impChain l φ = match l with
      | [] => φ
      | ψ :: rest => ψ.imp (impChain rest φ) := by
  cases l <;> rfl

/-- An empty antecedent list yields `φ` directly. -/
@[simp, grind =] theorem impChain_nil (φ : EpistemicFormula α) : impChain [] φ = φ := rfl

/-- Prepending `ψ` to the antecedent list adds an outer implication `ψ.imp`. -/
@[simp, grind =] theorem impChain_cons (ψ : EpistemicFormula α) (l : List (EpistemicFormula α))
    (φ : EpistemicFormula α) : impChain (ψ :: l) φ = ψ.imp (impChain l φ) := rfl

/-- Appending antecedent lists nests the resulting implication chains on the right. -/
theorem impChain_append (l₁ l₂ : List (EpistemicFormula α)) (φ : EpistemicFormula α) :
    impChain (l₁ ++ l₂) φ = impChain l₁ (impChain l₂ φ) := by
  induction l₁ with
  | nil => rfl
  | cons ψ l₁ ih => simp only [List.cons_append, impChain_cons, ih]

/-- Iterated knowledge modality $\mathrm{K}^n \varphi$ by recursion on $n \in \mathbb{N}$. -/
def iterKnow : ℕ → EpistemicFormula α → EpistemicFormula α
  | 0, φ => φ
  | n + 1, φ => .know (iterKnow n φ)

/-- Definitional expansion of `EpistemicFormula.iterKnow` by cases on `n : ℕ`. -/
lemma iterKnow_def (n : ℕ) (φ : EpistemicFormula α) :
    iterKnow n φ = match n with
      | 0 => φ
      | m + 1 => .know (iterKnow m φ) := by
  cases n <;> rfl

/-- Zero iterations of $\mathrm{K}$ leave `φ` unchanged. -/
@[simp, grind =] theorem iterKnow_zero (φ : EpistemicFormula α) : iterKnow 0 φ = φ := rfl

/-- Successor step of `EpistemicFormula.iterKnow` applies an outer `EpistemicFormula.know`. -/
@[simp, grind =] theorem iterKnow_succ (n : ℕ) (φ : EpistemicFormula α) :
    iterKnow (n + 1) φ = .know (iterKnow n φ) := rfl

/-- One iteration of `EpistemicFormula.iterKnow` coincides with `EpistemicFormula.know`. -/
theorem iterKnow_one (φ : EpistemicFormula α) : iterKnow 1 φ = φ.know := rfl

/-- Additive law $\mathrm{K}^{m+n} \varphi = \mathrm{K}^m (\mathrm{K}^n \varphi)$. -/
theorem iterKnow_add (m n : ℕ) (φ : EpistemicFormula α) :
    iterKnow (m + n) φ = iterKnow m (iterKnow n φ) := by
  induction m with
  | zero => simp only [Nat.zero_add, iterKnow_zero]
  | succ m ih => simp only [Nat.succ_add, iterKnow_succ, ih]

/-- A formula is basic if it is either a propositional atom or a knowledge formula `K(φ)`. -/
def IsBasic : EpistemicFormula α → Prop
  | .atom _ => True
  | .know _ => True
  | _ => False

/-- Definitional expansion of `EpistemicFormula.IsBasic` by structural cases. -/
lemma isBasic_def (φ : EpistemicFormula α) :
    φ.IsBasic = match φ with
      | .atom _ => True
      | .neg _ => False
      | .and _ _ => False
      | .or _ _ => False
      | .imp _ _ => False
      | .know _ => True := by
  cases φ <;> rfl

/-- Every propositional atom is basic. -/
@[simp, grind .] theorem isBasic_atom (p : α) : (atom p).IsBasic := trivial

/-- Every knowledge-prefixed formula is basic. -/
@[simp, grind .] theorem isBasic_know (φ : EpistemicFormula α) : φ.know.IsBasic := trivial

/-- No negation formula is basic. -/
@[simp, grind .] theorem not_isBasic_neg (φ : EpistemicFormula α) : ¬ φ.neg.IsBasic := id

/-- No conjunction formula is basic. -/
@[simp, grind .] theorem not_isBasic_and (φ ψ : EpistemicFormula α) : ¬ (φ.and ψ).IsBasic := id

/-- No disjunction formula is basic. -/
@[simp, grind .] theorem not_isBasic_or (φ ψ : EpistemicFormula α) : ¬ (φ.or ψ).IsBasic := id

/-- No conditional formula is basic. -/
@[simp, grind .] theorem not_isBasic_imp (φ ψ : EpistemicFormula α) : ¬ (φ.imp ψ).IsBasic := id

/-- Characterization of `EpistemicFormula.IsBasic` as atoms or knowledge formulas. -/
theorem isBasic_iff {φ : EpistemicFormula α} :
    φ.IsBasic ↔ (∃ p, φ = .atom p) ∨ ∃ ψ, φ = .know ψ := by
  cases φ with
  | atom p => exact ⟨fun _ ↦ Or.inl ⟨p, rfl⟩, fun _ ↦ trivial⟩
  | know ψ => exact ⟨fun _ ↦ Or.inr ⟨ψ, rfl⟩, fun _ ↦ trivial⟩
  | neg _ | and _ _ | or _ _ | imp _ _ =>
    exact ⟨False.elim, fun h ↦ h.elim (fun ⟨_, heq⟩ ↦ nomatch heq) (fun ⟨_, heq⟩ ↦ nomatch heq)⟩

end EpistemicFormula

/-! ### Epistemic Models and Truth Satisfaction -/

/-- A base-logic epistemic model assigning a Boolean truth value to each basic formula. -/
@[ext] structure EpistemicModel (α : Type u) : Type u where
  /-- Truth assignment on basic formulas. -/
  toFun : {φ : EpistemicFormula α // φ.IsBasic} → Bool

namespace EpistemicModel

variable {α : Type u}

/-- `FunLike` coercion from `EpistemicModel α` to functions on basic formulas. -/
instance instFunLike :
    FunLike (EpistemicModel α) {φ : EpistemicFormula α // φ.IsBasic} Bool where
  coe M := M.toFun
  coe_injective _ _ h := EpistemicModel.ext h

/-- Coercion to basic-formula valuations agrees with `EpistemicModel.toFun`. -/
@[simp, grind =] theorem toFun_eq_coe (M : EpistemicModel α) : M.toFun = M := rfl

/-- Evaluating a constructed model `⟨f⟩` at a basic formula `x` returns `f x`. -/
@[simp, grind =] theorem coe_mk (f : {φ : EpistemicFormula α // φ.IsBasic} → Bool)
    (x : {φ : EpistemicFormula α // φ.IsBasic}) : (⟨f⟩ : EpistemicModel α) x = f x := rfl

/-- Equivalence between `EpistemicModel α` and Boolean valuations on basic formulas. -/
def equivFun : EpistemicModel α ≃ ({φ : EpistemicFormula α // φ.IsBasic} → Bool) where
  toFun M := M
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `EpistemicModel.equivFun` yields the underlying function on basic formulas. -/
@[simp, grind =] theorem equivFun_apply (M : EpistemicModel α) : equivFun M = M := rfl

/-- Applying `EpistemicModel.equivFun.symm` constructs the model `⟨f⟩`. -/
@[simp, grind =] theorem equivFun_symm_apply
    (f : {φ : EpistemicFormula α // φ.IsBasic} → Bool) : equivFun.symm f = ⟨f⟩ := rfl

/-- Constructs an epistemic model from separate valuations on atoms and knowledge formulas. -/
def ofAtomAndKnow (atomVal : α → Bool) (knowVal : EpistemicFormula α → Bool) :
    EpistemicModel α where
  toFun
    | ⟨.atom p, _⟩ => atomVal p
    | ⟨.know ψ, _⟩ => knowVal ψ
    | ⟨.neg _, h⟩ => nomatch h
    | ⟨.and _ _, h⟩ => nomatch h
    | ⟨.or _ _, h⟩ => nomatch h
    | ⟨.imp _ _, h⟩ => nomatch h

/-- Evaluating `ofAtomAndKnow` on a propositional atom returns `atomVal p`. -/
@[simp, grind =] theorem ofAtomAndKnow_atom (atomVal : α → Bool)
    (knowVal : EpistemicFormula α → Bool) (p : α) :
    ofAtomAndKnow atomVal knowVal ⟨.atom p, trivial⟩ = atomVal p := rfl

/-- Evaluating `ofAtomAndKnow` on a knowledge formula returns `knowVal ψ`. -/
@[simp, grind =] theorem ofAtomAndKnow_know (atomVal : α → Bool)
    (knowVal : EpistemicFormula α → Bool) (ψ : EpistemicFormula α) :
    ofAtomAndKnow atomVal knowVal ⟨.know ψ, trivial⟩ = knowVal ψ := rfl

/-- Equivalence between epistemic models and pairs of atom and knowledge valuations. -/
def equivProd : EpistemicModel α ≃ (α → Bool) × (EpistemicFormula α → Bool) where
  toFun M := (fun p ↦ M ⟨.atom p, trivial⟩, fun ψ ↦ M ⟨.know ψ, trivial⟩)
  invFun v := ofAtomAndKnow v.1 v.2
  left_inv M := by
    ext ⟨φ, h⟩
    cases φ with
    | atom p => rfl
    | know ψ => rfl
    | neg _ | and _ _ | or _ _ | imp _ _ => exact False.elim h
  right_inv v := by
    ext <;> rfl

/-- Applying `EpistemicModel.equivProd` extracts the atom and knowledge components. -/
@[simp, grind =] theorem equivProd_apply (M : EpistemicModel α) :
    equivProd M = (fun p ↦ M ⟨.atom p, trivial⟩, fun ψ ↦ M ⟨.know ψ, trivial⟩) := rfl

/-- Applying `EpistemicModel.equivProd.symm` constructs `ofAtomAndKnow`. -/
@[simp, grind =] theorem equivProd_symm_apply
    (v : (α → Bool) × (EpistemicFormula α → Bool)) :
    equivProd.symm v = ofAtomAndKnow v.1 v.2 := rfl

/-- Truth relation $\mathscr{M} \models \varphi$ defined recursively on `EpistemicFormula α`. -/
def Satisfies (M : EpistemicModel α) : EpistemicFormula α → Prop
  | .atom p => M ⟨.atom p, trivial⟩ = true
  | .neg φ => ¬ M.Satisfies φ
  | .and φ ψ => M.Satisfies φ ∧ M.Satisfies ψ
  | .or φ ψ => M.Satisfies φ ∨ M.Satisfies ψ
  | .imp φ ψ => ¬ M.Satisfies φ ∨ M.Satisfies ψ
  | .know φ => M ⟨.know φ, trivial⟩ = true

/-- Definitional expansion of `EpistemicModel.Satisfies` by structural cases. -/
lemma satisfies_def (M : EpistemicModel α) (φ : EpistemicFormula α) :
    M.Satisfies φ = match φ with
      | .atom p => M ⟨.atom p, trivial⟩ = true
      | .neg ψ => ¬ M.Satisfies ψ
      | .and ψ χ => M.Satisfies ψ ∧ M.Satisfies χ
      | .or ψ χ => M.Satisfies ψ ∨ M.Satisfies χ
      | .imp ψ χ => ¬ M.Satisfies ψ ∨ M.Satisfies χ
      | .know ψ => M ⟨.know ψ, trivial⟩ = true := by
  cases φ <;> rfl

/-- Satisfaction of a basic formula agrees directly with the model's assigned Boolean value. -/
theorem satisfies_of_isBasic (M : EpistemicModel α) {φ : EpistemicFormula α} (h : φ.IsBasic) :
    M.Satisfies φ ↔ M ⟨φ, h⟩ = true := by
  cases φ with
  | atom p => exact Iff.rfl
  | know ψ => exact Iff.rfl
  | neg _ | and _ _ | or _ _ | imp _ _ => exact False.elim h

/-- Satisfaction of a propositional atom holds iff `M` assigns `true` to it. -/
@[simp, grind =] theorem satisfies_atom (M : EpistemicModel α) (p : α) :
    M.Satisfies (.atom p) ↔ M ⟨.atom p, trivial⟩ = true := Iff.rfl

/-- Satisfaction of a knowledge formula holds iff `M` assigns `true` to it. -/
@[simp, grind =] theorem satisfies_know (M : EpistemicModel α) (φ : EpistemicFormula α) :
    M.Satisfies (.know φ) ↔ M ⟨.know φ, trivial⟩ = true := Iff.rfl

/-- Satisfaction of a negation $\neg \varphi$ holds iff `M` does not satisfy `φ`. -/
@[simp, grind =] theorem satisfies_neg (M : EpistemicModel α) (φ : EpistemicFormula α) :
    M.Satisfies φ.neg ↔ ¬ M.Satisfies φ := Iff.rfl

/-- Satisfaction of a conjunction $\varphi \wedge \psi$ holds iff `M` satisfies both conjuncts. -/
@[simp, grind =] theorem satisfies_and (M : EpistemicModel α) (φ ψ : EpistemicFormula α) :
    M.Satisfies (φ.and ψ) ↔ M.Satisfies φ ∧ M.Satisfies ψ := Iff.rfl

/-- Satisfaction of a disjunction $\varphi \vee \psi$ holds iff `M` satisfies either disjunct. -/
@[simp, grind =] theorem satisfies_or (M : EpistemicModel α) (φ ψ : EpistemicFormula α) :
    M.Satisfies (φ.or ψ) ↔ M.Satisfies φ ∨ M.Satisfies ψ := Iff.rfl

/-- Satisfaction of $\varphi \rightarrow \psi$ holds iff `M.Satisfies φ → M.Satisfies ψ`. -/
@[simp, grind =] theorem satisfies_imp (M : EpistemicModel α) (φ ψ : EpistemicFormula α) :
    M.Satisfies (φ.imp ψ) ↔ (M.Satisfies φ → M.Satisfies ψ) := by
  rw [satisfies_def]; exact imp_iff_not_or.symm

/-- Disjunctive characterization $\neg M \models \varphi \lor M \models \psi$ of implication. -/
theorem satisfies_imp_iff_not_or (M : EpistemicModel α) (φ ψ : EpistemicFormula α) :
    M.Satisfies (φ.imp ψ) ↔ ¬ M.Satisfies φ ∨ M.Satisfies ψ := Iff.rfl

/-- Satisfaction of $\varphi \leftrightarrow \psi$ holds iff satisfaction agrees on both sides. -/
@[simp, grind =] theorem satisfies_iff (M : EpistemicModel α) (φ ψ : EpistemicFormula α) :
    M.Satisfies (φ.iff ψ) ↔ (M.Satisfies φ ↔ M.Satisfies ψ) := by
  rw [EpistemicFormula.iff_def, satisfies_and, satisfies_imp, satisfies_imp]
  exact iff_iff_implies_and_implies.symm

/-- Satisfaction of an implication chain holds iff all antecedents imply the consequent. -/
theorem satisfies_impChain (M : EpistemicModel α) (l : List (EpistemicFormula α))
    (φ : EpistemicFormula α) :
    M.Satisfies (EpistemicFormula.impChain l φ) ↔ ((∀ ψ ∈ l, M.Satisfies ψ) → M.Satisfies φ) := by
  induction l with
  | nil => simp
  | cons χ l ih =>
    simp only [EpistemicFormula.impChain_cons, satisfies_imp, List.mem_cons, forall_eq_or_imp, ih]
    exact ⟨fun h ⟨hχ, hl⟩ ↦ h hχ hl, fun h hχ hl ↦ h ⟨hχ, hl⟩⟩

/-- Satisfaction of an atom in `ofAtomAndKnow` reduces to `atomVal p = true`. -/
@[simp high, grind =] theorem satisfies_ofAtomAndKnow_atom (atomVal : α → Bool)
    (knowVal : EpistemicFormula α → Bool) (p : α) :
    (ofAtomAndKnow atomVal knowVal).Satisfies (.atom p) ↔ atomVal p = true := Iff.rfl

/-- Satisfaction of a knowledge formula in `ofAtomAndKnow` reduces to `knowVal ψ = true`. -/
@[simp high, grind =] theorem satisfies_ofAtomAndKnow_know (atomVal : α → Bool)
    (knowVal : EpistemicFormula α → Bool) (ψ : EpistemicFormula α) :
    (ofAtomAndKnow atomVal knowVal).Satisfies (.know ψ) ↔ knowVal ψ = true := Iff.rfl

/-- Theory satisfaction $\mathscr{M} \models T$: every formula in `T` is true in `M`. -/
def SatisfiesTheory (M : EpistemicModel α) (T : Set (EpistemicFormula α)) : Prop :=
  ∀ φ ∈ T, M.Satisfies φ

/-- Definitional expansion of `EpistemicModel.SatisfiesTheory`. -/
lemma satisfiesTheory_def (M : EpistemicModel α) (T : Set (EpistemicFormula α)) :
    M.SatisfiesTheory T = ∀ φ ∈ T, M.Satisfies φ := rfl

/-- Characterization of `EpistemicModel.SatisfiesTheory`. -/
theorem satisfiesTheory_iff (M : EpistemicModel α) (T : Set (EpistemicFormula α)) :
    M.SatisfiesTheory T ↔ ∀ φ ∈ T, M.Satisfies φ := Iff.rfl

/-- Every epistemic model satisfies the empty theory. -/
@[simp] theorem satisfiesTheory_empty (M : EpistemicModel α) : M.SatisfiesTheory ∅ :=
  fun _ h ↦ False.elim h

/-- Theory satisfaction on a singleton reduces to formula satisfaction. -/
@[simp] theorem satisfiesTheory_singleton (M : EpistemicModel α) (φ : EpistemicFormula α) :
    M.SatisfiesTheory {φ} ↔ M.Satisfies φ := by
  simp [satisfiesTheory_iff]

/-- Theory satisfaction on `insert φ T` decomposes into `φ` and `T`. -/
@[simp] theorem satisfiesTheory_insert (M : EpistemicModel α) (φ : EpistemicFormula α)
    (T : Set (EpistemicFormula α)) :
    M.SatisfiesTheory (insert φ T) ↔ M.Satisfies φ ∧ M.SatisfiesTheory T := by
  simp [satisfiesTheory_iff]

/-- Theory satisfaction on a union holds iff both constituent theories are satisfied. -/
@[simp] theorem satisfiesTheory_union (M : EpistemicModel α)
    (T₁ T₂ : Set (EpistemicFormula α)) :
    M.SatisfiesTheory (T₁ ∪ T₂) ↔ M.SatisfiesTheory T₁ ∧ M.SatisfiesTheory T₂ := by
  simp only [satisfiesTheory_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩,
    fun ⟨h₁, h₂⟩ φ hφ ↦ hφ.elim (h₁ φ) (h₂ φ)⟩

/-- Theory satisfaction on a set union holds iff every member theory is satisfied. -/
@[simp] theorem satisfiesTheory_sUnion (M : EpistemicModel α)
    (S : Set (Set (EpistemicFormula α))) :
    M.SatisfiesTheory (⋃₀ S) ↔ ∀ T ∈ S, M.SatisfiesTheory T := by
  simp only [satisfiesTheory_iff, Set.mem_sUnion]
  exact ⟨fun h T hT φ hφ ↦ h φ ⟨T, hT, hφ⟩, fun h φ ⟨T, hT, hφ⟩ ↦ h T hT φ hφ⟩

/-- Theory satisfaction on an indexed union holds iff every component theory is satisfied. -/
@[simp] theorem satisfiesTheory_iUnion {ι : Sort*} (M : EpistemicModel α)
    (T : ι → Set (EpistemicFormula α)) :
    M.SatisfiesTheory (⋃ i, T i) ↔ ∀ i, M.SatisfiesTheory (T i) := by
  simp only [satisfiesTheory_iff, Set.mem_iUnion]
  exact ⟨fun h i φ hφ ↦ h φ ⟨i, hφ⟩, fun h φ ⟨i, hφ⟩ ↦ h i φ hφ⟩

/-- Theory satisfaction on `Set.univ` holds iff every formula is satisfied. -/
@[simp] theorem satisfiesTheory_univ (M : EpistemicModel α) :
    M.SatisfiesTheory Set.univ ↔ ∀ φ, M.Satisfies φ := by
  simp [satisfiesTheory_iff]

/-- Monotonicity of theory satisfaction with respect to theory inclusion. -/
theorem SatisfiesTheory.mono {M : EpistemicModel α} {T₁ T₂ : Set (EpistemicFormula α)}
    (hsub : T₁ ⊆ T₂) (h : M.SatisfiesTheory T₂) : M.SatisfiesTheory T₁ :=
  fun _ hφ ↦ h _ (hsub hφ)

end EpistemicModel

/-! ### Entailment, Validity, and Compactness -/

namespace EpistemicFormula

variable {α : Type u}

/-- Semantic entailment $T \models \varphi$: every epistemic model satisfying `T` satisfies `φ`. -/
def Entails (T : Set (EpistemicFormula α)) (φ : EpistemicFormula α) : Prop :=
  ∀ M : EpistemicModel α, M.SatisfiesTheory T → M.Satisfies φ

/-- Definitional expansion of `EpistemicFormula.Entails`. -/
lemma entails_def (T : Set (EpistemicFormula α)) (φ : EpistemicFormula α) :
    Entails T φ = ∀ M : EpistemicModel α, M.SatisfiesTheory T → M.Satisfies φ := rfl

/-- Characterization of `EpistemicFormula.Entails`. -/
theorem entails_iff (T : Set (EpistemicFormula α)) (φ : EpistemicFormula α) :
    Entails T φ ↔ ∀ M : EpistemicModel α, M.SatisfiesTheory T → M.Satisfies φ := Iff.rfl

/-- Every formula belonging to `T` is entailed by `T`. -/
theorem entails_of_mem {T : Set (EpistemicFormula α)} {φ : EpistemicFormula α} (h : φ ∈ T) :
    Entails T φ :=
  fun _ hM ↦ hM φ h

/-- Monotonicity of semantic entailment under theory inclusion. -/
theorem Entails.mono {T₁ T₂ : Set (EpistemicFormula α)} (hsub : T₁ ⊆ T₂)
    {φ : EpistemicFormula α} (h : Entails T₁ φ) : Entails T₂ φ :=
  fun _ hM ↦ h _ (hM.mono hsub)

/-- Modus ponens for semantic entailment. -/
theorem Entails.mp {T : Set (EpistemicFormula α)} {φ ψ : EpistemicFormula α}
    (himp : Entails T (φ.imp ψ)) (hφ : Entails T φ) : Entails T ψ :=
  fun M hM ↦ (EpistemicModel.satisfies_imp M φ ψ).mp (himp M hM) (hφ M hM)

/-- Semantic deduction theorem:
$T \models \varphi \rightarrow \psi$ iff $T \cup \{\varphi\} \models \psi$. -/
theorem entails_imp_iff (T : Set (EpistemicFormula α)) (φ ψ : EpistemicFormula α) :
    Entails T (φ.imp ψ) ↔ Entails (insert φ T) ψ := by
  simp only [entails_iff, EpistemicModel.satisfies_imp, EpistemicModel.satisfiesTheory_insert]
  exact ⟨fun h M ⟨hφ, hT⟩ ↦ h M hT hφ, fun h M hT hφ ↦ h M ⟨hφ, hT⟩⟩

/-- Validity $\models \varphi$: `φ` is entailed by the empty theory. -/
def Valid (φ : EpistemicFormula α) : Prop := Entails ∅ φ

/-- Definitional expansion of `EpistemicFormula.Valid`. -/
lemma valid_def (φ : EpistemicFormula α) : φ.Valid = Entails ∅ φ := rfl

/-- Characterization of `EpistemicFormula.Valid` as satisfaction in every epistemic model. -/
theorem valid_iff_forall_satisfies (φ : EpistemicFormula α) :
    φ.Valid ↔ ∀ M : EpistemicModel α, M.Satisfies φ := by
  simp [valid_def, entails_iff]

/-- Every valid formula is entailed by any theory `T`. -/
theorem Valid.entails {φ : EpistemicFormula α} (h : φ.Valid) (T : Set (EpistemicFormula α)) :
    Entails T φ :=
  h.mono (Set.empty_subset T)

/-- For any atom `p`, $\mathrm{K}p \vee \neg \mathrm{K}p$ is valid in base epistemic logic. -/
theorem valid_know_or_neg_know (p : α) : ((atom p).know.or (atom p).know.neg).Valid := by
  rw [valid_iff_forall_satisfies]
  intro M
  simp only [EpistemicModel.satisfies_or, EpistemicModel.satisfies_neg]
  exact Classical.em _

/-- For any atom `p`, $\mathrm{K}(p \vee \neg p)$ is not valid in base epistemic logic. -/
theorem not_valid_know_or_neg (p : α) : ¬ ((atom p).or (atom p).neg).know.Valid := by
  rw [valid_iff_forall_satisfies]
  intro h
  have hm := h (EpistemicModel.ofAtomAndKnow (fun _ ↦ true) (fun _ ↦ false))
  rw [EpistemicModel.satisfies_ofAtomAndKnow_know] at hm
  exact Bool.noConfusion hm

private def toPropForm :
    EpistemicFormula α → PropForm {φ : EpistemicFormula α // φ.IsBasic}
  | .atom p => .var ⟨.atom p, trivial⟩
  | .neg φ => .neg φ.toPropForm
  | .and φ ψ => .and φ.toPropForm ψ.toPropForm
  | .or φ ψ => .or φ.toPropForm ψ.toPropForm
  | .imp φ ψ => .imp φ.toPropForm ψ.toPropForm
  | .know φ => .var ⟨.know φ, trivial⟩

private lemma eval_toPropForm_eq_true_iff (M : EpistemicModel α) (φ : EpistemicFormula α) :
    φ.toPropForm.eval M = true ↔ M.Satisfies φ := by
  induction φ with
  | atom p => simp [toPropForm]
  | know ψ => simp [toPropForm]
  | neg ψ ih =>
    simp only [toPropForm, PropForm.eval_neg, Bool.not_eq_eq_eq_not, Bool.not_true,
      EpistemicModel.satisfies_neg]
    cases h : ψ.toPropForm.eval M
    · exact ⟨fun _ hsat ↦ Bool.noConfusion (h ▸ ih.mpr hsat), fun _ ↦ rfl⟩
    · exact ⟨fun h' ↦ Bool.noConfusion h', fun hnot ↦ False.elim (hnot (ih.mp h))⟩
  | and ψ χ ih₁ ih₂ =>
    simp only [toPropForm, PropForm.eval_and, Bool.and_eq_true, EpistemicModel.satisfies_and,
      ih₁, ih₂]
  | or ψ χ ih₁ ih₂ =>
    simp only [toPropForm, PropForm.eval_or, Bool.or_eq_true, EpistemicModel.satisfies_or,
      ih₁, ih₂]
  | imp ψ χ ih₁ ih₂ =>
    simp only [toPropForm, PropForm.eval_imp_eq_true_iff, EpistemicModel.satisfies_imp,
      ih₁, ih₂]

private lemma entails_iff_propForm_semanticEntails (T : Set (EpistemicFormula α))
    (φ : EpistemicFormula α) :
    Entails T φ ↔ PropForm.SemanticEntails (toPropForm '' T) φ.toPropForm := by
  rw [entails_iff, PropForm.semanticEntails_iff]
  constructor
  · intro h v hv
    rw [PropForm.satisfiesTheory_iff] at hv
    have hM : (⟨v⟩ : EpistemicModel α).SatisfiesTheory T := by
      intro ψ hψ
      exact (eval_toPropForm_eq_true_iff ⟨v⟩ ψ).mp (hv ψ.toPropForm ⟨ψ, hψ, rfl⟩)
    exact (eval_toPropForm_eq_true_iff ⟨v⟩ φ).mpr (h ⟨v⟩ hM)
  · intro h M hM
    apply (eval_toPropForm_eq_true_iff M φ).mp
    apply h M
    rw [PropForm.satisfiesTheory_iff]
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (eval_toPropForm_eq_true_iff M ψ).mpr (hM ψ hψ)

private lemma hilbertProves_impChain_iff (Γ : Set (PropForm {φ : EpistemicFormula α // φ.IsBasic}))
    (l : List (EpistemicFormula α)) (φ : EpistemicFormula α) :
    PropForm.HilbertProves Γ (impChain l φ).toPropForm ↔
      PropForm.HilbertProves (Γ ∪ toPropForm '' {ψ | ψ ∈ l}) φ.toPropForm := by
  induction l generalizing Γ with
  | nil =>
    simp
  | cons χ l ih =>
    simp only [impChain_cons, toPropForm]
    rw [PropForm.hilbertProves_imp_iff, ih (insert χ.toPropForm Γ)]
    have hset : insert χ.toPropForm Γ ∪ toPropForm '' {ψ | ψ ∈ l} =
        Γ ∪ toPropForm '' {ψ | ψ ∈ χ :: l} := by
      ext ω
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq,
        List.mem_cons]
      constructor
      · rintro ((rfl | hΓ) | ⟨ψ, hψ, rfl⟩)
        · exact Or.inr ⟨χ, Or.inl rfl, rfl⟩
        · exact Or.inl hΓ
        · exact Or.inr ⟨ψ, Or.inr hψ, rfl⟩
      · rintro (hΓ | ⟨ψ, rfl | hψ, rfl⟩)
        · exact Or.inl (Or.inr hΓ)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨ψ, hψ, rfl⟩
    rw [hset]

/-- Semantic compactness: $T \models \varphi$ iff some finite subset
$T_0 \subseteq T$ entails $\varphi$. -/
theorem entails_iff_exists_finset_subset (T : Set (EpistemicFormula α))
    (φ : EpistemicFormula α) :
    Entails T φ ↔
      ∃ T₀ : Finset (EpistemicFormula α),
        (↑T₀ : Set (EpistemicFormula α)) ⊆ T ∧ Entails (↑T₀) φ := by
  classical
  constructor
  · intro h
    rw [entails_iff_propForm_semanticEntails, ← PropForm.hilbertProves_iff_semanticEntails,
      PropForm.hilbertProves_iff_exists_finset_subset] at h
    rcases h with ⟨Δ, hΔ, hproves⟩
    have hmem : ∀ ω ∈ Δ.toList, ω ∈ toPropForm '' T :=
      fun ω hω ↦ hΔ (Finset.mem_coe.mpr (Finset.mem_toList.mp hω))
    let l : List (EpistemicFormula α) := Δ.toList.pmap (fun _ hω ↦ Classical.choose hω) hmem
    let T₀ : Finset (EpistemicFormula α) := l.toFinset
    refine ⟨T₀, ?_, ?_⟩
    · intro ψ hψ
      change ψ ∈ l.toFinset at hψ
      rw [List.mem_toFinset] at hψ
      rcases List.mem_pmap.mp hψ with ⟨ω, hω, rfl⟩
      exact (Classical.choose_spec (hmem ω hω)).1
    · rw [entails_iff_propForm_semanticEntails, ← PropForm.hilbertProves_iff_semanticEntails]
      have himage : toPropForm '' (↑T₀ : Set (EpistemicFormula α)) = (↑Δ : Set _) := by
        ext ω
        simp only [T₀, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
        constructor
        · rintro ⟨ψ, hψ, rfl⟩
          rcases List.mem_pmap.mp hψ with ⟨χ, hχ, rfl⟩
          rw [(Classical.choose_spec (hmem χ hχ)).2]
          exact Finset.mem_toList.mp hχ
        · intro hω
          have hω' := Finset.mem_toList.mpr hω
          exact ⟨Classical.choose (hmem ω hω'),
            List.mem_pmap.mpr ⟨ω, hω', rfl⟩,
            (Classical.choose_spec (hmem ω hω')).2⟩
      exact himage ▸ hproves
  · rintro ⟨T₀, hT₀, h⟩
    exact h.mono hT₀

/-- Compactness via implication chains: $T \models \varphi$ iff some finite list
in $T$ forms a valid implication chain into $\varphi$. -/
theorem entails_iff_exists_impChain_valid (T : Set (EpistemicFormula α))
    (φ : EpistemicFormula α) :
    Entails T φ ↔
      ∃ l : List (EpistemicFormula α), (∀ ψ ∈ l, ψ ∈ T) ∧ (impChain l φ).Valid := by
  classical
  constructor
  · intro h
    rcases (entails_iff_exists_finset_subset T φ).mp h with ⟨T₀, hT₀, hEnt⟩
    refine ⟨T₀.toList, fun ψ hψ ↦ hT₀ (Finset.mem_coe.mpr (Finset.mem_toList.mp hψ)), ?_⟩
    rw [valid_def, entails_iff_propForm_semanticEntails, Set.image_empty,
      ← PropForm.hilbertProves_iff_semanticEntails, hilbertProves_impChain_iff, Set.empty_union]
    have hset : ({ψ : EpistemicFormula α | ψ ∈ T₀.toList} : Set (EpistemicFormula α)) = ↑T₀ := by
      ext ψ; simp [Finset.mem_toList]
    rw [hset, PropForm.hilbertProves_iff_semanticEntails]
    exact (entails_iff_propForm_semanticEntails (↑T₀) φ).mp hEnt
  · rintro ⟨l, hl, hval⟩
    intro M hM
    exact (EpistemicModel.satisfies_impChain M l φ).mp
      ((valid_iff_forall_satisfies _).mp hval M) (fun ψ hψ ↦ hM ψ (hl ψ hψ))

/-- Indexed-tuple form of implication-chain compactness over `Fin n`. -/
theorem entails_iff_exists_fin_impChain_valid (T : Set (EpistemicFormula α))
    (φ : EpistemicFormula α) :
    Entails T φ ↔
      ∃ (n : ℕ) (ψ : Fin n → EpistemicFormula α),
        (∀ i, ψ i ∈ T) ∧ (impChain (List.ofFn ψ) φ).Valid := by
  rw [entails_iff_exists_impChain_valid]
  constructor
  · rintro ⟨l, hl, hval⟩
    refine ⟨l.length, fun i ↦ l[i], fun i ↦ hl _ (List.getElem_mem i.isLt), ?_⟩
    simpa [List.ofFn_getElem] using hval
  · rintro ⟨n, ψ, hψ, hval⟩
    refine ⟨List.ofFn ψ, fun χ hχ ↦ ?_, hval⟩
    rcases List.mem_ofFn.mp hχ with ⟨i, rfl⟩
    exact hψ i

/-! ### Consistency, Closed Theories, Modal Schemas, and Simulated Necessitation -/

/-- A theory `T` is consistent if some epistemic model satisfies every formula in `T`. -/
def IsConsistent (T : Set (EpistemicFormula α)) : Prop :=
  ∃ M : EpistemicModel α, M.SatisfiesTheory T

/-- Definitional expansion of `EpistemicFormula.IsConsistent`. -/
lemma isConsistent_def (T : Set (EpistemicFormula α)) :
    IsConsistent T = ∃ M : EpistemicModel α, M.SatisfiesTheory T := rfl

/-- Characterization of `EpistemicFormula.IsConsistent`. -/
@[simp, grind =] theorem isConsistent_iff (T : Set (EpistemicFormula α)) :
    IsConsistent T ↔ ∃ M : EpistemicModel α, M.SatisfiesTheory T := Iff.rfl

/-- The empty theory is consistent. -/
theorem isConsistent_empty : IsConsistent (∅ : Set (EpistemicFormula α)) :=
  ⟨EpistemicModel.ofAtomAndKnow (fun _ ↦ false) (fun _ ↦ false),
    EpistemicModel.satisfiesTheory_empty _⟩

/-- Every subtheory of a consistent theory is consistent. -/
theorem IsConsistent.mono {T₁ T₂ : Set (EpistemicFormula α)} (hsub : T₁ ⊆ T₂)
    (h : IsConsistent T₂) : IsConsistent T₁ :=
  let ⟨M, hM⟩ := h
  ⟨M, hM.mono hsub⟩

/-- A theory `T` is closed if `φ ∈ T` implies `K(φ) ∈ T` for every formula `φ`. -/
def IsClosed (T : Set (EpistemicFormula α)) : Prop := know '' T ⊆ T

/-- Definitional expansion of `EpistemicFormula.IsClosed`. -/
lemma isClosed_def (T : Set (EpistemicFormula α)) : IsClosed T = (know '' T ⊆ T) := rfl

/-- Pointwise characterization of `EpistemicFormula.IsClosed`. -/
@[simp, grind =] theorem isClosed_iff (T : Set (EpistemicFormula α)) :
    IsClosed T ↔ ∀ φ ∈ T, φ.know ∈ T :=
  Set.image_subset_iff

/-- The empty theory is closed. -/
theorem isClosed_empty : IsClosed (∅ : Set (EpistemicFormula α)) := by
  simp

/-- The universal theory `Set.univ` is closed. -/
theorem isClosed_univ : IsClosed (Set.univ : Set (EpistemicFormula α)) := by
  simp

/-- Any intersection of closed theories is closed. -/
theorem IsClosed.sInter {S : Set (Set (EpistemicFormula α))} (hS : ∀ T ∈ S, IsClosed T) :
    IsClosed (⋂₀ S) := by
  rw [isClosed_iff]
  intro φ hφ T hT
  exact (isClosed_iff T).mp (hS T hT) φ (hφ T hT)

/-- The intersection of two closed theories is closed. -/
theorem IsClosed.inter {T₁ T₂ : Set (EpistemicFormula α)} (h₁ : IsClosed T₁)
    (h₂ : IsClosed T₂) : IsClosed (T₁ ∩ T₂) := by
  rw [isClosed_iff]
  intro φ ⟨hφ₁, hφ₂⟩
  exact ⟨(isClosed_iff T₁).mp h₁ φ hφ₁, (isClosed_iff T₂).mp h₂ φ hφ₂⟩

/-- The union of two closed theories is closed. -/
theorem IsClosed.union {T₁ T₂ : Set (EpistemicFormula α)} (h₁ : IsClosed T₁)
    (h₂ : IsClosed T₂) : IsClosed (T₁ ∪ T₂) := by
  rw [isClosed_iff]
  intro φ hφ
  exact hφ.elim (fun h ↦ Or.inl ((isClosed_iff T₁).mp h₁ φ h))
    (fun h ↦ Or.inr ((isClosed_iff T₂).mp h₂ φ h))

/-- A closed theory contains every finite iteration $\mathrm{K}^n \varphi$ of its members. -/
theorem IsClosed.iterKnow_mem {T : Set (EpistemicFormula α)} (hT : IsClosed T)
    {φ : EpistemicFormula α} (hφ : φ ∈ T) (n : ℕ) : iterKnow n φ ∈ T := by
  induction n with
  | zero => exact hφ
  | succ n ih => exact (isClosed_iff T).mp hT _ ih

/-- The smallest closed theory containing `T`. -/
def knowClosure (T : Set (EpistemicFormula α)) : Set (EpistemicFormula α) :=
  ⋂₀ {U : Set (EpistemicFormula α) | T ⊆ U ∧ IsClosed U}

/-- Definitional expansion of `EpistemicFormula.knowClosure`. -/
lemma knowClosure_def (T : Set (EpistemicFormula α)) :
    knowClosure T = ⋂₀ {U : Set (EpistemicFormula α) | T ⊆ U ∧ IsClosed U} := rfl

/-- Every theory `T` is contained in its closure `knowClosure T`. -/
theorem subset_knowClosure (T : Set (EpistemicFormula α)) : T ⊆ knowClosure T :=
  fun _ hφ _ ⟨hTU, _⟩ ↦ hTU hφ

/-- The closure `knowClosure T` is closed under `EpistemicFormula.know`. -/
theorem isClosed_knowClosure (T : Set (EpistemicFormula α)) : IsClosed (knowClosure T) :=
  IsClosed.sInter fun _ ⟨_, hU⟩ ↦ hU

/-- `knowClosure T` is contained in every closed superset `U` of `T`. -/
theorem knowClosure_minimal {T U : Set (EpistemicFormula α)} (hTU : T ⊆ U) (hU : IsClosed U) :
    knowClosure T ⊆ U :=
  Set.sInter_subset_of_mem ⟨hTU, hU⟩

/-- `knowClosure T` is the least element among closed supersets of `T`. -/
theorem isLeast_knowClosure (T : Set (EpistemicFormula α)) :
    IsLeast {U : Set (EpistemicFormula α) | T ⊆ U ∧ IsClosed U} (knowClosure T) :=
  ⟨⟨subset_knowClosure T, isClosed_knowClosure T⟩, fun _ ⟨hTU, hU⟩ ↦ knowClosure_minimal hTU hU⟩

/-- Monotonicity of `EpistemicFormula.knowClosure` with respect to inclusion. -/
theorem knowClosure_mono {T₁ T₂ : Set (EpistemicFormula α)} (hsub : T₁ ⊆ T₂) :
    knowClosure T₁ ⊆ knowClosure T₂ :=
  knowClosure_minimal (hsub.trans (subset_knowClosure T₂)) (isClosed_knowClosure T₂)

/-- A closed theory coincides with its own knowledge closure. -/
theorem knowClosure_eq_self_of_isClosed {T : Set (EpistemicFormula α)} (hT : IsClosed T) :
    knowClosure T = T :=
  Set.Subset.antisymm (knowClosure_minimal Set.Subset.rfl hT) (subset_knowClosure T)

/-- Elements of `knowClosure T` are precisely formulas $\mathrm{K}^n \psi$ for $\psi \in T$. -/
theorem mem_knowClosure_iff_iterKnow {T : Set (EpistemicFormula α)} {φ : EpistemicFormula α} :
    φ ∈ knowClosure T ↔ ∃ (n : ℕ) (ψ : EpistemicFormula α), ψ ∈ T ∧ φ = iterKnow n ψ := by
  constructor
  · intro hφ
    let U : Set (EpistemicFormula α) :=
      {χ | ∃ (n : ℕ) (ψ : EpistemicFormula α), ψ ∈ T ∧ χ = iterKnow n ψ}
    have hTU : T ⊆ U := fun ψ hψ ↦ ⟨0, ψ, hψ, rfl⟩
    have hU : IsClosed U := by
      rw [isClosed_iff]
      rintro _ ⟨n, ψ, hψ, rfl⟩
      exact ⟨n + 1, ψ, hψ, rfl⟩
    exact knowClosure_minimal hTU hU hφ
  · rintro ⟨n, ψ, hψ, rfl⟩
    exact (isClosed_knowClosure T).iterKnow_mem (subset_knowClosure T hψ) n

/-- Structural case split on membership in `knowClosure T`. -/
theorem mem_knowClosure_cases {T : Set (EpistemicFormula α)} {φ : EpistemicFormula α} :
    φ ∈ knowClosure T ↔ φ ∈ T ∨ ∃ ψ ∈ knowClosure T, φ = ψ.know := by
  constructor
  · intro hφ
    rcases mem_knowClosure_iff_iterKnow.mp hφ with ⟨n, ψ, hψ, rfl⟩
    cases n with
    | zero => exact Or.inl hψ
    | succ m =>
      exact Or.inr ⟨iterKnow m ψ, mem_knowClosure_iff_iterKnow.mpr ⟨m, ψ, hψ, rfl⟩, rfl⟩
  · rintro (h | ⟨ψ, hψ, rfl⟩)
    · exact subset_knowClosure T h
    · exact (isClosed_iff (knowClosure T)).mp (isClosed_knowClosure T) ψ hψ

/-- Schema $\mathbf{V}$: all formulas $\mathrm{K}\varphi$ such that $\varphi$ is valid. -/
def schemaV : Set (EpistemicFormula α) :=
  {χ | ∃ φ : EpistemicFormula α, φ.Valid ∧ χ = φ.know}

/-- Definitional expansion of `EpistemicFormula.schemaV`. -/
lemma schemaV_def :
    (schemaV : Set (EpistemicFormula α)) = {χ | ∃ φ : EpistemicFormula α, φ.Valid ∧ χ = φ.know} :=
  rfl

/-- Membership characterization for `EpistemicFormula.schemaV`. -/
@[simp, grind =] theorem mem_schemaV_iff {χ : EpistemicFormula α} :
    χ ∈ (schemaV : Set (EpistemicFormula α)) ↔ ∃ φ : EpistemicFormula α, φ.Valid ∧ χ = φ.know :=
  Iff.rfl

/-- Every valid formula `φ` yields `φ.know ∈ schemaV`. -/
theorem know_mem_schemaV {φ : EpistemicFormula α} (h : φ.Valid) :
    φ.know ∈ (schemaV : Set (EpistemicFormula α)) :=
  ⟨φ, h, rfl⟩

/-- Schema $\mathbf{K}$: all distribution formulas
$\mathrm{K}(\varphi \rightarrow \psi) \rightarrow$
$(\mathrm{K}\varphi \rightarrow \mathrm{K}\psi)$. -/
def schemaK : Set (EpistemicFormula α) :=
  {χ | ∃ φ ψ : EpistemicFormula α, χ = (φ.imp ψ).know.imp (φ.know.imp ψ.know)}

/-- Definitional expansion of `EpistemicFormula.schemaK`. -/
lemma schemaK_def :
    (schemaK : Set (EpistemicFormula α)) =
      {χ | ∃ φ ψ : EpistemicFormula α, χ = (φ.imp ψ).know.imp (φ.know.imp ψ.know)} :=
  rfl

/-- Membership characterization for `EpistemicFormula.schemaK`. -/
@[simp, grind =] theorem mem_schemaK_iff {χ : EpistemicFormula α} :
    χ ∈ (schemaK : Set (EpistemicFormula α)) ↔
      ∃ φ ψ : EpistemicFormula α, χ = (φ.imp ψ).know.imp (φ.know.imp ψ.know) :=
  Iff.rfl

/-- Every pair `(φ, ψ)` yields an instance of `EpistemicFormula.schemaK`. -/
theorem mem_schemaK (φ ψ : EpistemicFormula α) :
    (φ.imp ψ).know.imp (φ.know.imp ψ.know) ∈ (schemaK : Set (EpistemicFormula α)) :=
  ⟨φ, ψ, rfl⟩

/-- Schema $\mathbf{T}$: all factivity formulas $\mathrm{K}\varphi \rightarrow \varphi$. -/
def schemaT : Set (EpistemicFormula α) :=
  {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ}

/-- Definitional expansion of `EpistemicFormula.schemaT`. -/
lemma schemaT_def :
    (schemaT : Set (EpistemicFormula α)) = {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ} :=
  rfl

/-- Membership characterization for `EpistemicFormula.schemaT`. -/
@[simp, grind =] theorem mem_schemaT_iff {χ : EpistemicFormula α} :
    χ ∈ (schemaT : Set (EpistemicFormula α)) ↔ ∃ φ : EpistemicFormula α, χ = φ.know.imp φ :=
  Iff.rfl

/-- Every formula `φ` yields an instance `φ.know.imp φ ∈ schemaT`. -/
theorem mem_schemaT (φ : EpistemicFormula α) :
    φ.know.imp φ ∈ (schemaT : Set (EpistemicFormula α)) :=
  ⟨φ, rfl⟩

/-- Schema $\mathbf{KK}$ (also called $\mathbf{4}$): all formulas
$\mathrm{K}\varphi \rightarrow \mathrm{K}\mathrm{K}\varphi$. -/
def schemaKK : Set (EpistemicFormula α) :=
  {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.know.know}

/-- Definitional expansion of `EpistemicFormula.schemaKK`. -/
lemma schemaKK_def :
    (schemaKK : Set (EpistemicFormula α)) =
      {χ | ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.know.know} :=
  rfl

/-- Membership characterization for `EpistemicFormula.schemaKK`. -/
@[simp, grind =] theorem mem_schemaKK_iff {χ : EpistemicFormula α} :
    χ ∈ (schemaKK : Set (EpistemicFormula α)) ↔
      ∃ φ : EpistemicFormula α, χ = φ.know.imp φ.know.know :=
  Iff.rfl

/-- Every formula `φ` yields an instance `φ.know.imp φ.know.know ∈ schemaKK`. -/
theorem mem_schemaKK (φ : EpistemicFormula α) :
    φ.know.imp φ.know.know ∈ (schemaKK : Set (EpistemicFormula α)) :=
  ⟨φ, rfl⟩

/-- Schema $\mathbf{5}$: all negative introspection formulas
$\neg \mathrm{K}\varphi \rightarrow \mathrm{K}\neg \mathrm{K}\varphi$. -/
def schema5 : Set (EpistemicFormula α) :=
  {χ | ∃ φ : EpistemicFormula α, χ = φ.know.neg.imp φ.know.neg.know}

/-- Definitional expansion of `EpistemicFormula.schema5`. -/
lemma schema5_def :
    (schema5 : Set (EpistemicFormula α)) =
      {χ | ∃ φ : EpistemicFormula α, χ = φ.know.neg.imp φ.know.neg.know} :=
  rfl

/-- Membership characterization for `EpistemicFormula.schema5`. -/
@[simp, grind =] theorem mem_schema5_iff {χ : EpistemicFormula α} :
    χ ∈ (schema5 : Set (EpistemicFormula α)) ↔
      ∃ φ : EpistemicFormula α, χ = φ.know.neg.imp φ.know.neg.know :=
  Iff.rfl

/-- Every formula `φ` yields an instance `φ.know.neg.imp φ.know.neg.know ∈ schema5`. -/
theorem mem_schema5 (φ : EpistemicFormula α) :
    φ.know.neg.imp φ.know.neg.know ∈ (schema5 : Set (EpistemicFormula α)) :=
  ⟨φ, rfl⟩

/-- Simulated Necessitation: if `T` is closed and includes `schemaV` and `schemaK`, then
`Entails T φ` implies `Entails T φ.know`. -/
theorem entails_know_of_isClosed {T : Set (EpistemicFormula α)} (hT : IsClosed T)
    (hV : schemaV ⊆ T) (hK : schemaK ⊆ T) {φ : EpistemicFormula α} (hφ : Entails T φ) :
    Entails T φ.know := by
  rcases (entails_iff_exists_impChain_valid T φ).mp hφ with ⟨l, hl, hval⟩
  have hbase : Entails T (impChain l φ).know := entails_of_mem (hV (know_mem_schemaV hval))
  clear hφ hval
  induction l with
  | nil => exact hbase
  | cons ψ l ih =>
    have hψ : ψ ∈ T := hl ψ List.mem_cons_self
    have hl' : ∀ χ ∈ l, χ ∈ T := fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)
    have hk : Entails T ((ψ.imp (impChain l φ)).know.imp (ψ.know.imp (impChain l φ).know)) :=
      entails_of_mem (hK (mem_schemaK ψ (impChain l φ)))
    have hk' : Entails T (ψ.know.imp (impChain l φ).know) := hk.mp hbase
    have hψk : Entails T ψ.know := entails_of_mem ((isClosed_iff T).mp hT ψ hψ)
    exact ih hl' (hk'.mp hψk)

end EpistemicFormula

end Papers.arxiv_2307_05053

end
