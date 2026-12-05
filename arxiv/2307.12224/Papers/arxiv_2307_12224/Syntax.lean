module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew T. Walter, Ankit Kumar, Panagiotis
   Manolios, "Calculational Proofs in ACL2s", arXiv:2307.12224v1,
   https://arxiv.org/abs/2307.12224v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs

import Mathlib.Data.List.Basic

/-!
# Calculational Proof Format, ACL2 Theories, and Hint Effects

This module formalizes the calculational proof grammar (Section 3, Figure `fig:grm`,
`main.tex:824-888`), ACL2 theory definitions and theory expressions (Section 4,
`main.tex:915-961`), hint-effect table (Section 4, Table `tab:hints`, `main.tex:1024-1062`),
and syntactic exportation (`export(E)`, `main.tex:534-537, 1081, 1148`) from
Walter, Kumar, and Manolios, *Calculational Proofs in ACL2s* (`arXiv:2307.12224`).

Propositional formulas are represented directly on `Cslib.Logic.PL.Proposition`, reusing
`Cslib.Logic.finiteAnd` and `Cslib.Logic.PL.CPL`.

## Main definitions

* `Papers.«arxiv-2307.12224».ProofType`, `Hint`, `PropRel`, `CalcAtom`, `CalcStep`,
  `PropChain`, `TermChain`, `SimpleProof`, `InductiveProof`, `CalcProof`: abstract syntax
  matching Figure `fig:grm`.
* `Papers.«arxiv-2307.12224».TheoryName`, `TheoryExpr`, `TheoryEnv`: ACL2 theories
  (`min`, `arith`, `arith-5`, `type-prescription`, `executable`, `contract`,
  `min-executable`, `full`) and theory expression evaluation (`main.tex:915-961`).
* `Papers.«arxiv-2307.12224».HintEffect`, `HintLookup`, `hintEffect`, `evalHints`:
  triple `(hyps, rules, instances)` implementing Table `tab:hints` (`main.tex:1024-1062`).
* `Papers.«arxiv-2307.12224».splitImp`, `exportation`: syntactic exportation converting
  nested implications `α ⇒ (β ⇒ γ)` to `(α ∧ β) ⇒ γ` (`main.tex:534-537, 1081, 1148`).

## Main results

* `Papers.«arxiv-2307.12224».exportation_idemp`: syntactic idempotence
  `export(export(E)) = export(E)`.
* `Papers.«arxiv-2307.12224».hintEffect_*`: exact characterization of every row of
  Table `tab:hints`.
* `Papers.«arxiv-2307.12224».TheoryEnv.min_subset_contract` and related theory inclusions.
-/

public section

namespace Papers.arxiv_2307_12224

open Cslib.Logic Cslib.Logic.PL

section Formulas

variable {Atom : Type*}

/-- Bi-implication `a ↔ b` encoded in `Cslib.Logic.PL.Proposition`. -/
def propIff (a b : Proposition Atom) : Proposition Atom :=
  Proposition.and (Proposition.imp a b) (Proposition.imp b a)

/-- Expansion of `propIff a b` as `(a → b) ∧ (b → a)`. -/
theorem propIff_eq (a b : Proposition Atom) :
    propIff a b = Proposition.and (Proposition.imp a b) (Proposition.imp b a) := by rfl

/-- Flatten top-level conjunctions into a list of conjuncts. -/
def flattenAnd : Proposition Atom → List (Proposition Atom)
  | .and a b => flattenAnd a ++ flattenAnd b
  | p => [p]

@[simp]
theorem flattenAnd_and (a b : Proposition Atom) :
    flattenAnd (Proposition.and a b) = flattenAnd a ++ flattenAnd b := by rfl

@[simp]
theorem flattenAnd_atom (x : Atom) :
    flattenAnd (Proposition.atom x) = [Proposition.atom x] := by rfl

@[simp]
theorem flattenAnd_falsum :
    flattenAnd (Proposition.falsum : Proposition Atom) = [Proposition.falsum] := by rfl

@[simp]
theorem flattenAnd_or (a b : Proposition Atom) :
    flattenAnd (Proposition.or a b) = [Proposition.or a b] := by rfl

@[simp]
theorem flattenAnd_imp (a b : Proposition Atom) :
    flattenAnd (Proposition.imp a b) = [Proposition.imp a b] := by rfl

/-- Predicate distinguishing non-conjunction formulas. -/
def isNotAnd : Proposition Atom → Prop
  | .and _ _ => False
  | _ => True

/-- Every formula produced by `flattenAnd` is not a top-level conjunction. -/
theorem flattenAnd_isNotAnd (p : Proposition Atom) : ∀ q ∈ flattenAnd p, isNotAnd q := by
  induction p with
  | and a b iha ihb =>
    intro q hq
    rw [flattenAnd_and, List.mem_append] at hq
    rcases hq with ha | hb
    · exact iha q ha
    · exact ihb q hb
  | atom _ =>
    intro q hq
    have h : q = _ := List.mem_singleton.mp hq
    subst h; trivial
  | falsum =>
    intro q hq
    have h : q = _ := List.mem_singleton.mp hq
    subst h; trivial
  | or _ _ _ _ =>
    intro q hq
    have h : q = _ := List.mem_singleton.mp hq
    subst h; trivial
  | imp _ _ _ _ =>
    intro q hq
    have h : q = _ := List.mem_singleton.mp hq
    subst h; trivial

/-- `flattenAnd` always returns a non-empty list. -/
theorem flattenAnd_ne_nil (p : Proposition Atom) : flattenAnd p ≠ [] := by
  induction p with
  | and a b iha _ =>
    rw [flattenAnd_and]
    exact List.append_ne_nil_of_left_ne_nil iha _
  | _ => simp [flattenAnd]

/-- `flattenAnd` is a singleton on any non-conjunction formula. -/
theorem flattenAnd_of_isNotAnd {p : Proposition Atom} (hp : isNotAnd p) :
    flattenAnd p = [p] := by
  cases p with
  | and _ _ => exact False.elim hp
  | _ => rfl

/-- Right-nested conjunction of a list without an extra trailing `⊤` when non-empty. -/
def mkAnd : List (Proposition Atom) → Proposition Atom
  | [] => ⊤
  | [a] => a
  | a :: b :: rest => Proposition.and a (mkAnd (b :: rest))

@[simp]
theorem mkAnd_nil : mkAnd ([] : List (Proposition Atom)) = ⊤ := by rfl

@[simp]
theorem mkAnd_singleton (a : Proposition Atom) : mkAnd [a] = a := by rfl

@[simp]
theorem mkAnd_cons_cons (a b : Proposition Atom) (rest : List (Proposition Atom)) :
    mkAnd (a :: b :: rest) = Proposition.and a (mkAnd (b :: rest)) := by rfl

/-- Flattening `mkAnd` recovers a non-empty list of non-conjunction formulas. -/
theorem flattenAnd_mkAnd {hs : List (Proposition Atom)} (hne : hs ≠ [])
    (hnot : ∀ q ∈ hs, isNotAnd q) : flattenAnd (mkAnd hs) = hs := by
  match hs with
  | [] => exact False.elim (hne rfl)
  | [a] =>
    rw [mkAnd_singleton]
    exact flattenAnd_of_isNotAnd (hnot a (List.mem_cons_self ..))
  | a :: b :: rest =>
    rw [mkAnd_cons_cons, flattenAnd_and,
      flattenAnd_of_isNotAnd (hnot a (List.mem_cons_self ..)),
      flattenAnd_mkAnd (List.cons_ne_nil b rest)
        (fun q hq ↦ hnot q (List.mem_cons_of_mem a hq)),
      List.singleton_append]

/-- Split a formula into its exported hypotheses `Hyp_E` and non-implication conclusion
`Conc_E` (`main.tex:1152-1153`), treating canonical `⊤` (`⊥ → ⊥`) as an atomic conclusion. -/
def splitImp : Proposition Atom → List (Proposition Atom) × Proposition Atom
  | .imp .falsum .falsum => ([], .imp .falsum .falsum)
  | .imp a b =>
    let res := splitImp b
    (flattenAnd a ++ res.1, res.2)
  | p => ([], p)

@[simp]
theorem splitImp_atom (x : Atom) :
    splitImp (Proposition.atom x) = ([], Proposition.atom x) := by rfl

@[simp]
theorem splitImp_falsum :
    splitImp (Proposition.falsum : Proposition Atom) = ([], Proposition.falsum) := by rfl

@[simp]
theorem splitImp_and (a b : Proposition Atom) :
    splitImp (Proposition.and a b) = ([], Proposition.and a b) := by rfl

@[simp]
theorem splitImp_or (a b : Proposition Atom) :
    splitImp (Proposition.or a b) = ([], Proposition.or a b) := by rfl

@[simp]
theorem splitImp_verum :
    splitImp (⊤ : Proposition Atom) = ([], ⊤) := by rfl

/-- Splitting a non-`⊤` implication extracts `flattenAnd a` prepended to `splitImp b`. -/
theorem splitImp_imp_of_ne_verum {a b : Proposition Atom}
    (h : ¬(a = .falsum ∧ b = .falsum)) :
    splitImp (Proposition.imp a b) = (flattenAnd a ++ (splitImp b).1, (splitImp b).2) := by
  cases a with
  | falsum =>
    cases b with
    | falsum => exact False.elim (h ⟨rfl, rfl⟩)
    | _ => rfl
  | _ => rfl

/-- Hypotheses extracted by `splitImp` are all non-conjunction formulas. -/
theorem splitImp_fst_isNotAnd (p : Proposition Atom) :
    ∀ q ∈ (splitImp p).1, isNotAnd q := by
  induction p with
  | imp a b _ ihb =>
    cases a with
    | falsum =>
      cases b with
      | falsum =>
        intro q hq
        simp [splitImp] at hq
      | _ =>
        intro q hq
        simp only [splitImp, List.mem_append] at hq
        rcases hq with ha | hb
        · exact flattenAnd_isNotAnd _ q ha
        · exact ihb q hb
    | _ =>
      intro q hq
      simp only [splitImp, List.mem_append] at hq
      rcases hq with ha | hb
      · exact flattenAnd_isNotAnd _ q ha
      · exact ihb q hb
  | _ =>
    intro q hq
    simp [splitImp] at hq

/-- The conclusion produced by `splitImp` is already split (`splitImp c = ([], c)`). -/
theorem splitImp_snd_fixed (p : Proposition Atom) :
    splitImp (splitImp p).2 = ([], (splitImp p).2) := by
  induction p with
  | imp a b _ ihb =>
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl
      | _ => exact ihb
    | _ => exact ihb
  | _ => rfl

/-- Exportation (`export(E)`, `main.tex:534-537, 1081, 1148`): recursively converts
`α ⇒ (β ⇒ γ)` into `(α ∧ β) ⇒ γ` with flattened antecedent conjunctions. -/
def exportation (p : Proposition Atom) : Proposition Atom :=
  match splitImp p with
  | ([], c) => c
  | (hs, c) => Proposition.imp (mkAnd hs) c

/-- Characterization of `exportation` when `splitImp` produces no hypotheses. -/
theorem exportation_of_splitImp_nil {p c : Proposition Atom}
    (h : splitImp p = ([], c)) : exportation p = c := by
  unfold exportation
  rw [h]

/-- Characterization of `exportation` when `splitImp` produces a non-empty hypothesis list. -/
theorem exportation_of_splitImp_cons {p a c : Proposition Atom} {rest : List (Proposition Atom)}
    (h : splitImp p = (a :: rest, c)) :
    exportation p = Proposition.imp (mkAnd (a :: rest)) c := by
  unfold exportation
  rw [h]

/-- Syntactic idempotence of exportation: `export(export(p)) = export(p)`
(supporting Algorithm 2 line `main.tex:1148`). -/
theorem exportation_idemp (p : Proposition Atom) :
    exportation (exportation p) = exportation p := by
  have hfixed := splitImp_snd_fixed p
  have hnot := splitImp_fst_isNotAnd p
  unfold exportation
  cases hsp : splitImp p with
  | mk hs c =>
    rw [hsp] at hfixed hnot
    cases hs with
    | nil =>
      simp only [hfixed]
    | cons h t =>
      cases hmk : mkAnd (h :: t) with
      | falsum =>
        cases c with
        | falsum =>
          dsimp only
          rw [hmk]
          simp [splitImp]
        | atom _ | and _ _ | or _ _ | imp _ _ =>
          have hflat : flattenAnd (mkAnd (h :: t)) = h :: t :=
            flattenAnd_mkAnd (List.cons_ne_nil h t) hnot
          rw [hmk] at hflat
          simp [splitImp, hfixed, hflat, hmk]
      | atom _ | and _ _ | or _ _ | imp _ _ =>
        have hflat : flattenAnd (mkAnd (h :: t)) = h :: t :=
          flattenAnd_mkAnd (List.cons_ne_nil h t) hnot
        rw [hmk] at hflat
        simp [splitImp, hfixed, hflat, hmk]

end Formulas

section Grammar

/-- Declaration kind `<Type>` from Figure `fig:grm` (`main.tex:852`). -/
inductive ProofType where
  /-- `Conjecture` -/
  | conjecture
  /-- `Property` -/
  | property
  /-- `Lemma` -/
  | lemma
  /-- `Theorem` -/
  | theorem
  /-- `Problem` -/
  | problem
deriving DecidableEq

/-- Binary relations on Boolean formulas in a calculational step (`==`, `=>`, `<=`). -/
inductive PropRel where
  /-- Boolean equivalence `==` (`↔`). -/
  | iff
  /-- Forward implication `=>` (`→`). -/
  | imp
  /-- Reverse implication `<=` (`←`). -/
  | revImp
deriving DecidableEq

/-- Apply a propositional binary relation to two formulas. -/
def PropRel.apply {Atom : Type*} :
    PropRel → Proposition Atom → Proposition Atom → Proposition Atom
  | .iff, a, b => propIff a b
  | .imp, a, b => Proposition.imp a b
  | .revImp, a, b => Proposition.imp b a

@[simp]
theorem PropRel.apply_iff {Atom : Type*} (a b : Proposition Atom) :
    PropRel.iff.apply a b = propIff a b := by rfl

@[simp]
theorem PropRel.apply_imp {Atom : Type*} (a b : Proposition Atom) :
    PropRel.imp.apply a b = Proposition.imp a b := by rfl

@[simp]
theorem PropRel.apply_revImp {Atom : Type*} (a b : Proposition Atom) :
    PropRel.revImp.apply a b = Proposition.imp b a := by rfl

/-- Atomic formula of the calculational logic: either a unary/nullary predicate `pred p`
(such as a type recognizer `(tlp x)` or `(rationalp a)`) or an ACL2 relation application
`rel r lhs rhs` (such as `(== (Q x) (I x))` or `(< (/ a b) (/ c d))`). -/
inductive CalcAtom (Pred Rel Term : Type*) where
  /-- Atomic predicate or type recognizer. -/
  | pred (p : Pred)
  /-- Binary relation applied to two ACL2 expressions/terms. -/
  | rel (r : Rel) (lhs rhs : Term)
deriving DecidableEq

/-- Justification hint `<Hint>` from Figure `fig:grm` (`main.tex:860-861`) and
Table `tab:hints` (`main.tex:1024-1062`), including the aliases `algebra` and `arith`
for `arithmetic` (`main.tex:1027`). -/
inductive Hint (Name FnName AxName Subst : Type*) where
  /-- Reference to a previously proved conjecture/property/lemma/theorem/problem,
  optionally with an explicit variable substitution. -/
  | lemmaRef (ty : ProofType) (name : Name) (subst : Option Subst)
  /-- Reference `C_i` to a context item. -/
  | ctxRef (idx : ℕ)
  /-- Reference `D_i` to a derived context item. -/
  | dtxRef (idx : ℕ)
  /-- Definition hint `Def f`. -/
  | defFn (fn : FnName)
  /-- Built-in axiom reference. -/
  | axiomRef (ax : AxName)
  /-- `cons axioms` (Table `tab:hints`, `main.tex:1051`). -/
  | consAxioms
  /-- `arithmetic` (Table `tab:hints`, `main.tex:1052`). -/
  | arithmetic
  /-- Alias `algebra` for `arithmetic` (`main.tex:1027`). -/
  | algebra
  /-- Alias `arith` for `arithmetic` (`main.tex:1027`). -/
  | arith
  /-- `evaluation` (Table `tab:hints`, `main.tex:1054`). -/
  | evaluation
  /-- `obvious` (Figure `fig:grm`, `main.tex:861`). -/
  | obvious
  /-- `PL` (Propositional Logic readability hint, Table `tab:hints`, `main.tex:1058`). -/
  | pl
  /-- `MP` (Modus Ponens readability hint, Table `tab:hints`, `main.tex:1057`). -/
  | mp
  /-- Composite hint `h₁, h₂` (`main.tex:861`). -/
  | combine (h₁ h₂ : Hint Name FnName AxName Subst)
deriving DecidableEq

/-- A single calculational proof step `(lhs, r, H, rhs)` (`main.tex:1094, 1141`),
supporting both propositional steps (e.g. `EWD-1297-5`) and term-level relational
steps (e.g. `qsort = isort`). -/
inductive CalcStep (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Propositional calculational step `lhs r {hints} rhs`. -/
  | prop (lhs : Proposition (CalcAtom Pred Rel Term)) (rel : PropRel)
      (hints : List (Hint Name FnName AxName Subst))
      (rhs : Proposition (CalcAtom Pred Rel Term))
  /-- Term-level relational calculational step `lhs r {hints} rhs`. -/
  | term (lhs : Term) (rel : Rel)
      (hints : List (Hint Name FnName AxName Subst)) (rhs : Term)

/-- The formula `lhs r rhs` asserted by a single `CalcStep`. -/
def CalcStep.toFormula {Pred Rel Term Name FnName AxName Subst : Type*} :
    CalcStep Pred Rel Term Name FnName AxName Subst → Proposition (CalcAtom Pred Rel Term)
  | .prop lhs r _ rhs => r.apply lhs rhs
  | .term lhs r _ rhs => Proposition.atom (.rel r lhs rhs)

/-- The justification hints attached to a `CalcStep`. -/
def CalcStep.hints {Pred Rel Term Name FnName AxName Subst : Type*} :
    CalcStep Pred Rel Term Name FnName AxName Subst → List (Hint Name FnName AxName Subst)
  | .prop _ _ hs _ => hs
  | .term _ _ hs _ => hs

@[simp]
theorem CalcStep.toFormula_prop {Pred Rel Term Name FnName AxName Subst : Type*}
    (lhs rhs : Proposition (CalcAtom Pred Rel Term)) (r : PropRel)
    (hs : List (Hint Name FnName AxName Subst)) :
    (CalcStep.prop lhs r hs rhs).toFormula = r.apply lhs rhs := by rfl

@[simp]
theorem CalcStep.toFormula_term {Pred Rel Term Name FnName AxName Subst : Type*}
    (lhs rhs : Term) (r : Rel) (hs : List (Hint Name FnName AxName Subst)) :
    (CalcStep.term (Pred := Pred) lhs r hs rhs).toFormula =
      Proposition.atom (.rel r lhs rhs) := by rfl

@[simp]
theorem CalcStep.hints_prop {Pred Rel Term Name FnName AxName Subst : Type*}
    (lhs rhs : Proposition (CalcAtom Pred Rel Term)) (r : PropRel)
    (hs : List (Hint Name FnName AxName Subst)) :
    (CalcStep.prop lhs r hs rhs).hints = hs := by rfl

@[simp]
theorem CalcStep.hints_term {Pred Rel Term Name FnName AxName Subst : Type*}
    (lhs rhs : Term) (r : Rel) (hs : List (Hint Name FnName AxName Subst)) :
    (CalcStep.term (Pred := Pred) lhs r hs rhs).hints = hs := by rfl

/-- A linked propositional calculational sequence `<Seq>` (`main.tex:858`):
`start r₁ {H₁} e₁ r₂ {H₂} e₂ ...`. -/
structure PropChain (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Initial expression of the calculational chain. -/
  start : Proposition (CalcAtom Pred Rel Term)
  /-- Successive `(relation, hints, next expression)` links. -/
  links : List (PropRel × List (Hint Name FnName AxName Subst) ×
    Proposition (CalcAtom Pred Rel Term))

/-- Convert a linked `PropChain` into its list of consecutive `CalcStep`s. -/
def PropChain.toStepsAux {Pred Rel Term Name FnName AxName Subst : Type*} :
    Proposition (CalcAtom Pred Rel Term) →
      List (PropRel × List (Hint Name FnName AxName Subst) ×
        Proposition (CalcAtom Pred Rel Term)) →
      List (CalcStep Pred Rel Term Name FnName AxName Subst)
  | _, [] => []
  | cur, (r, hs, nxt) :: rest =>
      CalcStep.prop cur r hs nxt :: PropChain.toStepsAux nxt rest

/-- Extract the step list of a `PropChain`. -/
def PropChain.toSteps {Pred Rel Term Name FnName AxName Subst : Type*}
    (c : PropChain Pred Rel Term Name FnName AxName Subst) :
    List (CalcStep Pred Rel Term Name FnName AxName Subst) :=
  PropChain.toStepsAux c.start c.links

/-- A linked term-level calculational sequence (such as `(Q x) == ... == (I x)` in
Listing `lst:isortqsortproof`, `main.tex:469-490`). -/
structure TermChain (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Initial term of the calculational chain. -/
  start : Term
  /-- Successive `(relation, hints, next term)` links. -/
  links : List (Rel × List (Hint Name FnName AxName Subst) × Term)

/-- Convert a linked `TermChain` into its list of consecutive `CalcStep`s. -/
def TermChain.toStepsAux {Pred Rel Term Name FnName AxName Subst : Type*} :
    Term → List (Rel × List (Hint Name FnName AxName Subst) × Term) →
      List (CalcStep Pred Rel Term Name FnName AxName Subst)
  | _, [] => []
  | cur, (r, hs, nxt) :: rest =>
      CalcStep.term cur r hs nxt :: TermChain.toStepsAux nxt rest

/-- Extract the step list of a `TermChain`. -/
def TermChain.toSteps {Pred Rel Term Name FnName AxName Subst : Type*}
    (c : TermChain Pred Rel Term Name FnName AxName Subst) :
    List (CalcStep Pred Rel Term Name FnName AxName Subst) :=
  TermChain.toStepsAux c.start c.links

/-- A named context entry `C_i : e` (`main.tex:854`). -/
@[ext]
structure CtxItem (Atom : Type*) where
  /-- Numeric index `i` of `C_i`. -/
  idx : ℕ
  /-- Formula `e`. -/
  formula : Proposition Atom

/-- A named derived-context entry `D_i : e {H}` (`main.tex:856, 1134-1135`). -/
@[ext]
structure DtxItem (Atom Name FnName AxName Subst : Type*) where
  /-- Numeric index `i` of `D_i`. -/
  idx : ℕ
  /-- Derived formula `d`. -/
  formula : Proposition Atom
  /-- Justification hints `H`. -/
  hints : List (Hint Name FnName AxName Subst)

/-- A non-inductive (simple) calculational proof matching `<Proof>` / `<Simple>` in
Figure `fig:grm` (`main.tex:837-842`) and Algorithm 2 (`main.tex:1133-1141`). -/
structure SimpleProof (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Original statement `S`. -/
  statement : Proposition (CalcAtom Pred Rel Term)
  /-- Optional user-supplied exportation `E`. -/
  exportation : Option (Proposition (CalcAtom Pred Rel Term))
  /-- Optional user-supplied contract completion `C`. -/
  contractCompletion : Option (Proposition (CalcAtom Pred Rel Term))
  /-- Context items `ℂ = [C_1, ..., C_k]`. -/
  context : List (CtxItem (CalcAtom Pred Rel Term))
  /-- Derived context items `𝔻 = [(D_1, H_1), ..., (D_m, H_m)]`. -/
  derivedContext : List (DtxItem (CalcAtom Pred Rel Term) Name FnName AxName Subst)
  /-- Optional explicit goal `G`. -/
  goal : Option (Proposition (CalcAtom Pred Rel Term))
  /-- Calculational proof steps `P`. -/
  steps : List (CalcStep Pred Rel Term Name FnName AxName Subst)

/-- An inductive calculational proof matching `<Inductive>` in Figure `fig:grm`
(`main.tex:844-850`). -/
structure InductiveProof (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Original inductive conjecture statement `S`. -/
  statement : Proposition (CalcAtom Pred Rel Term)
  /-- Optional user-supplied exportation `E`. -/
  exportation : Option (Proposition (CalcAtom Pred Rel Term))
  /-- Optional user-supplied contract completion `C`. -/
  contractCompletion : Option (Proposition (CalcAtom Pred Rel Term))
  /-- Induction scheme term (`Proof by: E`). -/
  proofBy : Term
  /-- Contract cases (`Contract Case n`). -/
  contractCases : List (ℕ × SimpleProof Pred Rel Term Name FnName AxName Subst)
  /-- Base cases (`Base Case n`). -/
  baseCases : List (ℕ × SimpleProof Pred Rel Term Name FnName AxName Subst)
  /-- Induction cases (`Induction Case n`). -/
  inductionCases : List (ℕ × SimpleProof Pred Rel Term Name FnName AxName Subst)

/-- All user-supplied sub-proof obligations of an `InductiveProof`. -/
def InductiveProof.allSubProofs {Pred Rel Term Name FnName AxName Subst : Type*}
    (p : InductiveProof Pred Rel Term Name FnName AxName Subst) :
    List (SimpleProof Pred Rel Term Name FnName AxName Subst) :=
  (p.contractCases.map Prod.snd) ++ (p.baseCases.map Prod.snd) ++ (p.inductionCases.map Prod.snd)

/-- Expansion of `InductiveProof.allSubProofs` into contract, base, and induction cases. -/
theorem InductiveProof.allSubProofs_eq {Pred Rel Term Name FnName AxName Subst : Type*}
    (p : InductiveProof Pred Rel Term Name FnName AxName Subst) :
    p.allSubProofs = (p.contractCases.map Prod.snd) ++ (p.baseCases.map Prod.snd) ++
      (p.inductionCases.map Prod.snd) := by rfl

/-- Top-level calculational proof `<Proof>` (`main.tex:837-840`). -/
structure CalcProof (Pred Rel Term Name FnName AxName Subst : Type*) where
  /-- Declaration kind (`Conjecture`, `Property`, `Lemma`, `Theorem`, `Problem`). -/
  proofType : ProofType
  /-- Fresh declaration name `V`. -/
  name : Name
  /-- Proof body: simple or inductive. -/
  body : Sum (SimpleProof Pred Rel Term Name FnName AxName Subst)
             (InductiveProof Pred Rel Term Name FnName AxName Subst)

end Grammar

section Theories

/-- Named ACL2 theories used by CPC (`main.tex:927-952`). -/
inductive TheoryName where
  /-- `arith-5` (`"arithmetic-5/top"`). -/
  | arith5
  /-- `min` (minimal theory + tau-system + booleanp + not). -/
  | min
  /-- `arith` (basic facts about `+` and `*`). -/
  | arith
  /-- `type-prescription`. -/
  | typePrescription
  /-- `executable` (`:executable-counterpart` rules). -/
  | executable
  /-- `contract` (`min` + `type-prescription` + `CONTRACT`/`CONTRACT-TP` rules). -/
  | contract
  /-- `min-executable` (`min` + `executable`). -/
  | minExecutable
  /-- `full` (complete active ACL2s theory). -/
  | full
deriving DecidableEq

/-- ACL2 theory expressions (`main.tex:957-961`): explicit rule lists, named theory
references `(theory 'x)`, and theory unions `(union-theories x y)`. -/
inductive TheoryExpr (Rule : Type*) where
  /-- Explicit list of rules. -/
  | ruleList (rs : List Rule)
  /-- Named theory reference `(theory 'x)`. -/
  | theoryRef (name : TheoryName)
  /-- Union of two theory expressions `(union-theories x y)`. -/
  | unionTheories (t₁ t₂ : TheoryExpr Rule)

/-- Denotational evaluation of a `TheoryExpr` relative to a named-theory lookup. -/
def TheoryExpr.eval {Rule : Type*} (lookup : TheoryName → Set Rule) :
    TheoryExpr Rule → Set Rule
  | .ruleList rs => {r | r ∈ rs}
  | .theoryRef name => lookup name
  | .unionTheories t₁ t₂ => t₁.eval lookup ∪ t₂.eval lookup

@[simp]
theorem TheoryExpr.eval_ruleList {Rule : Type*} (lookup : TheoryName → Set Rule)
    (rs : List Rule) :
    (TheoryExpr.ruleList rs).eval lookup = {r | r ∈ rs} := by rfl

@[simp]
theorem TheoryExpr.eval_theoryRef {Rule : Type*} (lookup : TheoryName → Set Rule)
    (name : TheoryName) :
    (TheoryExpr.theoryRef name).eval lookup = lookup name := by rfl

@[simp]
theorem TheoryExpr.eval_unionTheories {Rule : Type*} (lookup : TheoryName → Set Rule)
    (t₁ t₂ : TheoryExpr Rule) :
    (TheoryExpr.unionTheories t₁ t₂).eval lookup = t₁.eval lookup ∪ t₂.eval lookup := by rfl

/-- An ACL2s theory environment organizing the component rule sets described in
Section 4 (`main.tex:915-961`). Every rule is a formula in `Proposition Atom`. -/
structure TheoryEnv (Atom : Type*) where
  /-- Minimal theory `min` (contains classical propositional axioms `CPL Atom`). -/
  minRules : Set (Proposition Atom)
  /-- `min` includes classical propositional reasoning (`main.tex:933-940`). -/
  cpl_subset_min : CPL Atom ⊆ minRules
  /-- Basic arithmetic theory `arith` (`main.tex:941-942`). -/
  arithRules : Set (Proposition Atom)
  /-- Full arithmetic book `arith-5` (`main.tex:928-932`). -/
  arith5Rules : Set (Proposition Atom)
  /-- Type-prescription rules (`main.tex:943-944`). -/
  typePrescriptionRules : Set (Proposition Atom)
  /-- Executable-counterpart rules (`main.tex:945-946`). -/
  executableRules : Set (Proposition Atom)
  /-- Contract rules (`CONTRACT` and `CONTRACT-TP`, `main.tex:947-949`). -/
  contractNamedRules : Set (Proposition Atom)
  /-- Additional admitted user definitions, axioms, and lemmas in the full ACL2s world. -/
  extraRules : Set (Proposition Atom)

/-- `contract` theory: `min ∪ type-prescription ∪ contract-named` (`main.tex:947-949`). -/
def TheoryEnv.contract {Atom : Type*} (env : TheoryEnv Atom) : Set (Proposition Atom) :=
  env.minRules ∪ env.typePrescriptionRules ∪ env.contractNamedRules

/-- `min-executable` theory: `min ∪ executable` (`main.tex:950-951`). -/
def TheoryEnv.minExecutable {Atom : Type*} (env : TheoryEnv Atom) : Set (Proposition Atom) :=
  env.minRules ∪ env.executableRules

/-- `full` theory: union of all active rule sets in the ACL2s environment. -/
def TheoryEnv.full {Atom : Type*} (env : TheoryEnv Atom) : Set (Proposition Atom) :=
  env.minRules ∪ env.arithRules ∪ env.arith5Rules ∪ env.typePrescriptionRules ∪
    env.executableRules ∪ env.contractNamedRules ∪ env.extraRules

/-- Lookup function mapping each `TheoryName` to its rule set in `env`. -/
def TheoryEnv.lookup {Atom : Type*} (env : TheoryEnv Atom) : TheoryName → Set (Proposition Atom)
  | .arith5 => env.arith5Rules
  | .min => env.minRules
  | .arith => env.arithRules
  | .typePrescription => env.typePrescriptionRules
  | .executable => env.executableRules
  | .contract => env.contract
  | .minExecutable => env.minExecutable
  | .full => env.full

/-- Proof-step theory `min + contract + Rules + Uinst` from Algorithm 1 (`main.tex:1101`). -/
def TheoryEnv.stepTheory {Atom : Type*} (env : TheoryEnv Atom)
    (rules instances : List (Proposition Atom)) : Set (Proposition Atom) :=
  env.minRules ∪ env.contract ∪ {p | p ∈ rules} ∪ {p | p ∈ instances}

/-- Any formula in `env.minRules` belongs to `env.stepTheory`. -/
theorem TheoryEnv.mem_stepTheory_of_min {Atom : Type*} (env : TheoryEnv Atom)
    {rules instances : List (Proposition Atom)} {p : Proposition Atom}
    (h : p ∈ env.minRules) : p ∈ env.stepTheory rules instances :=
  Or.inl (Or.inl (Or.inl h))

/-- Any formula in `env.typePrescriptionRules` belongs to `env.stepTheory`. -/
theorem TheoryEnv.mem_stepTheory_of_typePrescription {Atom : Type*} (env : TheoryEnv Atom)
    {rules instances : List (Proposition Atom)} {p : Proposition Atom}
    (h : p ∈ env.typePrescriptionRules) : p ∈ env.stepTheory rules instances :=
  Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))

/-- Any hint-enabled rule belongs to `env.stepTheory`. -/
theorem TheoryEnv.mem_stepTheory_of_rule {Atom : Type*} (env : TheoryEnv Atom)
    {rules instances : List (Proposition Atom)} {p : Proposition Atom}
    (h : p ∈ rules) : p ∈ env.stepTheory rules instances :=
  Or.inl (Or.inr h)

/-- Any hint-enabled lemma instantiation belongs to `env.stepTheory`. -/
theorem TheoryEnv.mem_stepTheory_of_instance {Atom : Type*} (env : TheoryEnv Atom)
    {rules instances : List (Proposition Atom)} {p : Proposition Atom}
    (h : p ∈ instances) : p ∈ env.stepTheory rules instances :=
  Or.inr h

/-- `min` is a subset of `contract` (`main.tex:947`). -/
theorem TheoryEnv.min_subset_contract {Atom : Type*} (env : TheoryEnv Atom) :
    env.minRules ⊆ env.contract := by
  intro p hp
  exact Or.inl (Or.inl hp)

/-- `min` is a subset of `min-executable` (`main.tex:950`). -/
theorem TheoryEnv.min_subset_minExecutable {Atom : Type*} (env : TheoryEnv Atom) :
    env.minRules ⊆ env.minExecutable := by
  intro p hp
  exact Or.inl hp

/-- `min` is a subset of `full`. -/
theorem TheoryEnv.min_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.minRules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hp)))))

/-- `arith` is a subset of `full`. -/
theorem TheoryEnv.arith_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.arithRules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp)))))

/-- `arith-5` is a subset of `full`. -/
theorem TheoryEnv.arith5_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.arith5Rules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hp))))

/-- `type-prescription` is a subset of `full`. -/
theorem TheoryEnv.typePrescription_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.typePrescriptionRules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inl (Or.inl (Or.inr hp)))

/-- `executable` is a subset of `full`. -/
theorem TheoryEnv.executable_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.executableRules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inl (Or.inr hp))

/-- `contractNamedRules` is a subset of `full`. -/
theorem TheoryEnv.contractNamed_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.contractNamedRules ⊆ env.full := by
  intro p hp
  exact Or.inl (Or.inr hp)

/-- `extraRules` is a subset of `full`. -/
theorem TheoryEnv.extra_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.extraRules ⊆ env.full := by
  intro p hp
  exact Or.inr hp

/-- Membership characterization for `env.full`. -/
theorem TheoryEnv.mem_full_iff {Atom : Type*} (env : TheoryEnv Atom) {p : Proposition Atom} :
    p ∈ env.full ↔
      p ∈ env.minRules ∨ p ∈ env.arithRules ∨ p ∈ env.arith5Rules ∨
      p ∈ env.typePrescriptionRules ∨ p ∈ env.executableRules ∨
      p ∈ env.contractNamedRules ∨ p ∈ env.extraRules := by
  simp only [TheoryEnv.full, Set.mem_union, or_assoc]

/-- `contract` is a subset of `full`. -/
theorem TheoryEnv.contract_subset_full {Atom : Type*} (env : TheoryEnv Atom) :
    env.contract ⊆ env.full := by
  intro p hp
  rcases hp with (hmin | htp) | hc
  · exact env.min_subset_full hmin
  · exact Or.inl (Or.inl (Or.inl (Or.inr htp)))
  · exact Or.inl (Or.inr hc)

/-- When all hint-enabled rules and lemma instantiations belong to `env.full`, the
Algorithm 1 step theory `min + contract + Rules + Uinst` is a subset of `env.full`. -/
theorem TheoryEnv.stepTheory_subset_full {Atom : Type*} (env : TheoryEnv Atom)
    {rules instances : List (Proposition Atom)}
    (hrules : ∀ p ∈ rules, p ∈ env.full)
    (hinst : ∀ p ∈ instances, p ∈ env.full) :
    env.stepTheory rules instances ⊆ env.full := by
  intro p hp
  rcases hp with ((hmin | hcon) | hr) | hi
  · exact env.min_subset_full hmin
  · exact env.contract_subset_full hcon
  · exact hrules p hr
  · exact hinst p hi

end Theories

section Hints

/-- Triple `(hyps, rules, instances)` returned by `hint-effect` (`main.tex:1036-1042`,
Table `tab:hints`). -/
@[ext]
structure HintEffect (Atom : Type*) where
  /-- Hypotheses selected from context and derived context (`Hyps`). -/
  hyps : List (Proposition Atom)
  /-- Theory rules enabled by the hint (`Rules`). -/
  rules : List (Proposition Atom)
  /-- Lemma instantiations enabled by the hint (`Uinst`). -/
  instances : List (Proposition Atom)

/-- Empty hint effect `(∅, ∅, ∅)` (returned by readability hints `MP`, `PL`, `obvious`). -/
def HintEffect.empty {Atom : Type*} : HintEffect Atom :=
  ⟨[], [], []⟩

/-- Combine two hint effects componentwise. -/
def HintEffect.append {Atom : Type*} (e₁ e₂ : HintEffect Atom) : HintEffect Atom :=
  ⟨e₁.hyps ++ e₂.hyps, e₁.rules ++ e₂.rules, e₁.instances ++ e₂.instances⟩

@[simp]
theorem HintEffect.empty_hyps {Atom : Type*} : (HintEffect.empty (Atom := Atom)).hyps = [] := by
  rfl

@[simp]
theorem HintEffect.empty_rules {Atom : Type*} : (HintEffect.empty (Atom := Atom)).rules = [] := by
  rfl

@[simp]
theorem HintEffect.empty_instances {Atom : Type*} :
    (HintEffect.empty (Atom := Atom)).instances = [] := by rfl

@[simp]
theorem HintEffect.append_hyps {Atom : Type*} (e₁ e₂ : HintEffect Atom) :
    (e₁.append e₂).hyps = e₁.hyps ++ e₂.hyps := by rfl

@[simp]
theorem HintEffect.append_rules {Atom : Type*} (e₁ e₂ : HintEffect Atom) :
    (e₁.append e₂).rules = e₁.rules ++ e₂.rules := by rfl

@[simp]
theorem HintEffect.append_instances {Atom : Type*} (e₁ e₂ : HintEffect Atom) :
    (e₁.append e₂).instances = e₁.instances ++ e₂.instances := by rfl

/-- Resolution tables for evaluating hint names against the active context and ACL2s world
(Table `tab:hints`, `main.tex:1044-1062`). -/
structure HintLookup (Atom Name FnName AxName Subst : Type*) where
  /-- Lookup table for context items `C_i` (returning `[]` if not found). -/
  lookupCtx : ℕ → List (Proposition Atom)
  /-- Lookup table for derived context items `D_i` (returning `[]` if not found). -/
  lookupDtx : ℕ → List (Proposition Atom)
  /-- Rules enabled by `Def f`. -/
  defRules : FnName → List (Proposition Atom)
  /-- Rules enabled by an axiom reference. -/
  axiomRules : AxName → List (Proposition Atom)
  /-- Rules enabled by `cons axioms`. -/
  consRules : List (Proposition Atom)
  /-- Rules enabled by `arithmetic` (and aliases `algebra`, `arith`). -/
  arithRules : List (Proposition Atom)
  /-- Rules enabled by `evaluation`. -/
  evalRules : List (Proposition Atom)
  /-- Instantiated formulas produced by `Lemma foo [subst]`. -/
  lemmaInst : ProofType → Name → Option Subst → List (Proposition Atom)

/-- `hint-effect(h)` from Section 4 (`main.tex:1039-1062`, Table `tab:hints`), returning
`(hyps(h), rules(h), instances(h))`. -/
def hintEffect {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    Hint Name FnName AxName Subst → HintEffect Atom
  | .ctxRef i => ⟨lk.lookupCtx i, [], []⟩
  | .dtxRef i => ⟨lk.lookupDtx i, [], []⟩
  | .defFn f => ⟨[], lk.defRules f, []⟩
  | .axiomRef a => ⟨[], lk.axiomRules a, []⟩
  | .consAxioms => ⟨[], lk.consRules, []⟩
  | .arithmetic => ⟨[], lk.arithRules, []⟩
  | .algebra => ⟨[], lk.arithRules, []⟩
  | .arith => ⟨[], lk.arithRules, []⟩
  | .evaluation => ⟨[], lk.evalRules, []⟩
  | .lemmaRef ty name subst => ⟨[], [], lk.lemmaInst ty name subst⟩
  | .obvious => HintEffect.empty
  | .pl => HintEffect.empty
  | .mp => HintEffect.empty
  | .combine h₁ h₂ => (hintEffect lk h₁).append (hintEffect lk h₂)

/-- Evaluate a list of hints `H` into a combined `HintEffect`. -/
def evalHints {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    List (Hint Name FnName AxName Subst) → HintEffect Atom
  | [] => HintEffect.empty
  | h :: hs => (hintEffect lk h).append (evalHints lk hs)

@[simp]
theorem evalHints_nil {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    evalHints lk [] = HintEffect.empty := by rfl

@[simp]
theorem evalHints_cons {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst)
    (h : Hint Name FnName AxName Subst) (hs : List (Hint Name FnName AxName Subst)) :
    evalHints lk (h :: hs) = (hintEffect lk h).append (evalHints lk hs) := by rfl

/-- Table `tab:hints`: `C_i` contributes only hypotheses (`rules = []`, `instances = []`). -/
@[simp]
theorem hintEffect_ctxRef {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) (i : ℕ) :
    hintEffect lk (.ctxRef i) = ⟨lk.lookupCtx i, [], []⟩ := by rfl

/-- Table `tab:hints`: `D_i` contributes only hypotheses (`rules = []`, `instances = []`). -/
@[simp]
theorem hintEffect_dtxRef {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) (i : ℕ) :
    hintEffect lk (.dtxRef i) = ⟨lk.lookupDtx i, [], []⟩ := by rfl

/-- Table `tab:hints`: `Def f` contributes only rules. -/
@[simp]
theorem hintEffect_defFn {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) (f : FnName) :
    hintEffect lk (.defFn f) = ⟨[], lk.defRules f, []⟩ := by rfl

/-- Table `tab:hints`: an axiom reference contributes only rules. -/
@[simp]
theorem hintEffect_axiomRef {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) (a : AxName) :
    hintEffect lk (.axiomRef a) = ⟨[], lk.axiomRules a, []⟩ := by rfl

/-- Table `tab:hints`: `cons axioms` contributes only rules. -/
@[simp]
theorem hintEffect_consAxioms {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .consAxioms = ⟨[], lk.consRules, []⟩ := by rfl

/-- Table `tab:hints`: `arithmetic` contributes only arithmetic rules. -/
@[simp]
theorem hintEffect_arithmetic {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .arithmetic = ⟨[], lk.arithRules, []⟩ := by rfl

/-- `algebra` is an alias for `arithmetic` (`main.tex:1027`). -/
@[simp]
theorem hintEffect_algebra {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .algebra = ⟨[], lk.arithRules, []⟩ := by rfl

/-- `arith` is an alias for `arithmetic` (`main.tex:1027`). -/
@[simp]
theorem hintEffect_arith {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .arith = ⟨[], lk.arithRules, []⟩ := by rfl

/-- Table `tab:hints` & `main.tex:1027`: `algebra` and `arith` are exact aliases for
`arithmetic`, contributing only arithmetic rules. -/
theorem hintEffect_arith_aliases {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .algebra = hintEffect lk .arithmetic ∧
      hintEffect lk .arith = hintEffect lk .arithmetic ∧
      hintEffect lk .arithmetic = ⟨[], lk.arithRules, []⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- Table `tab:hints`: `evaluation` contributes only rules. -/
@[simp]
theorem hintEffect_evaluation {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .evaluation = ⟨[], lk.evalRules, []⟩ := by rfl

/-- Table `tab:hints`: `Lemma foo [subst]` contributes only lemma instantiations. -/
@[simp]
theorem hintEffect_lemmaRef {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst)
    (ty : ProofType) (name : Name) (subst : Option Subst) :
    hintEffect lk (.lemmaRef ty name subst) = ⟨[], [], lk.lemmaInst ty name subst⟩ := by rfl

/-- `MP` contributes no hypotheses, rules, or instances (Table `tab:hints`, `main.tex:1057`). -/
@[simp]
theorem hintEffect_mp {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .mp = HintEffect.empty := by rfl

/-- `PL` contributes no hypotheses, rules, or instances (Table `tab:hints`, `main.tex:1058`). -/
@[simp]
theorem hintEffect_pl {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .pl = HintEffect.empty := by rfl

/-- `obvious` contributes no hypotheses, rules, or instances. -/
@[simp]
theorem hintEffect_obvious {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .obvious = HintEffect.empty := by rfl

/-- Composite hint `h₁, h₂` appends the effects of `h₁` and `h₂`. -/
@[simp]
theorem hintEffect_combine {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst)
    (h₁ h₂ : Hint Name FnName AxName Subst) :
    hintEffect lk (.combine h₁ h₂) = (hintEffect lk h₁).append (hintEffect lk h₂) := by rfl

/-- Table `tab:hints` (`main.tex:1029-1033, 1057-1058`): `MP`, `PL`, and `obvious`
contribute no hypotheses, rules, or lemma instantiations. -/
theorem hintEffect_readability_empty {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst) :
    hintEffect lk .mp = HintEffect.empty ∧
      hintEffect lk .pl = HintEffect.empty ∧
      hintEffect lk .obvious = HintEffect.empty := by
  exact ⟨rfl, rfl, rfl⟩

/-- Consistency invariant on `HintLookup` relative to an active context list `ctx` and
theory `env.full`: `C_i` / `D_i` only return formulas present in `ctx`, and all rule/lemma
hints return formulas belonging to `env.full`. -/
structure HintLookup.ValidFor {Atom Name FnName AxName Subst : Type*}
    (lk : HintLookup Atom Name FnName AxName Subst)
    (env : TheoryEnv Atom) (ctx : List (Proposition Atom)) : Prop where
  /-- Context lookup returns only formulas in `ctx`. -/
  ctx_mem : ∀ i p, p ∈ lk.lookupCtx i → p ∈ ctx
  /-- Derived-context lookup returns only formulas in `ctx`. -/
  dtx_mem : ∀ i p, p ∈ lk.lookupDtx i → p ∈ ctx
  /-- Definition rules belong to `env.full`. -/
  def_mem : ∀ f p, p ∈ lk.defRules f → p ∈ env.full
  /-- Axiom rules belong to `env.full`. -/
  ax_mem : ∀ a p, p ∈ lk.axiomRules a → p ∈ env.full
  /-- Cons rules belong to `env.full`. -/
  cons_mem : ∀ p, p ∈ lk.consRules → p ∈ env.full
  /-- Arithmetic rules belong to `env.full`. -/
  arith_mem : ∀ p, p ∈ lk.arithRules → p ∈ env.full
  /-- Evaluation rules belong to `env.full`. -/
  eval_mem : ∀ p, p ∈ lk.evalRules → p ∈ env.full
  /-- Lemma instantiations belong to `env.full`. -/
  lemma_mem : ∀ ty name subst p, p ∈ lk.lemmaInst ty name subst → p ∈ env.full

/-- Monotonicity of `HintLookup.ValidFor` when the context list grows. -/
theorem HintLookup.ValidFor.mono_ctx {Atom Name FnName AxName Subst : Type*}
    {lk : HintLookup Atom Name FnName AxName Subst} {env : TheoryEnv Atom}
    {ctx₁ ctx₂ : List (Proposition Atom)}
    (h : lk.ValidFor env ctx₁) (hsub : ∀ p ∈ ctx₁, p ∈ ctx₂) :
    lk.ValidFor env ctx₂ where
  ctx_mem := fun i p hp ↦ hsub p (h.ctx_mem i p hp)
  dtx_mem := fun i p hp ↦ hsub p (h.dtx_mem i p hp)
  def_mem := h.def_mem
  ax_mem := h.ax_mem
  cons_mem := h.cons_mem
  arith_mem := h.arith_mem
  eval_mem := h.eval_mem
  lemma_mem := h.lemma_mem

/-- Every hypothesis returned by `hintEffect` belongs to `ctx`, and every rule or lemma
instance belongs to `env.full`. -/
theorem hintEffect_mem_of_valid {Atom Name FnName AxName Subst : Type*}
    {lk : HintLookup Atom Name FnName AxName Subst} {env : TheoryEnv Atom}
    {ctx : List (Proposition Atom)} (hvalid : lk.ValidFor env ctx)
    (h : Hint Name FnName AxName Subst) :
    (∀ p ∈ (hintEffect lk h).hyps, p ∈ ctx) ∧
      (∀ p ∈ (hintEffect lk h).rules, p ∈ env.full) ∧
      (∀ p ∈ (hintEffect lk h).instances, p ∈ env.full) := by
  induction h with
  | ctxRef i =>
    exact ⟨fun p hp ↦ hvalid.ctx_mem i p hp, by simp [hintEffect], by simp [hintEffect]⟩
  | dtxRef i =>
    exact ⟨fun p hp ↦ hvalid.dtx_mem i p hp, by simp [hintEffect], by simp [hintEffect]⟩
  | defFn f =>
    exact ⟨by simp [hintEffect], fun p hp ↦ hvalid.def_mem f p hp, by simp [hintEffect]⟩
  | axiomRef a =>
    exact ⟨by simp [hintEffect], fun p hp ↦ hvalid.ax_mem a p hp, by simp [hintEffect]⟩
  | consAxioms =>
    exact ⟨by simp [hintEffect], fun p hp ↦ hvalid.cons_mem p hp, by simp [hintEffect]⟩
  | arithmetic | algebra | arith =>
    exact ⟨by simp [hintEffect], fun p hp ↦ hvalid.arith_mem p hp, by simp [hintEffect]⟩
  | evaluation =>
    exact ⟨by simp [hintEffect], fun p hp ↦ hvalid.eval_mem p hp, by simp [hintEffect]⟩
  | lemmaRef ty name subst =>
    exact ⟨by simp [hintEffect], by simp [hintEffect],
      fun p hp ↦ hvalid.lemma_mem ty name subst p hp⟩
  | obvious | pl | mp =>
    exact ⟨by simp [hintEffect], by simp [hintEffect], by simp [hintEffect]⟩
  | combine h₁ h₂ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact ih₁.1 p hp₁
      · exact ih₂.1 p hp₂
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact ih₁.2.1 p hp₁
      · exact ih₂.2.1 p hp₂
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact ih₁.2.2 p hp₁
      · exact ih₂.2.2 p hp₂

/-- List-level version of `hintEffect_mem_of_valid` for `evalHints`. -/
theorem evalHints_mem_of_valid {Atom Name FnName AxName Subst : Type*}
    {lk : HintLookup Atom Name FnName AxName Subst} {env : TheoryEnv Atom}
    {ctx : List (Proposition Atom)} (hvalid : lk.ValidFor env ctx)
    (hs : List (Hint Name FnName AxName Subst)) :
    (∀ p ∈ (evalHints lk hs).hyps, p ∈ ctx) ∧
      (∀ p ∈ (evalHints lk hs).rules, p ∈ env.full) ∧
      (∀ p ∈ (evalHints lk hs).instances, p ∈ env.full) := by
  induction hs with
  | nil =>
    exact ⟨by simp, by simp, by simp⟩
  | cons h rest ih =>
    have hh := hintEffect_mem_of_valid hvalid h
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact hh.1 p hp₁
      · exact ih.1 p hp₂
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact hh.2.1 p hp₁
      · exact ih.2.1 p hp₂
    · intro p hp
      rcases List.mem_append.mp hp with hp₁ | hp₂
      · exact hh.2.2 p hp₁
      · exact ih.2.2 p hp₂

end Hints

end Papers.arxiv_2307_12224
