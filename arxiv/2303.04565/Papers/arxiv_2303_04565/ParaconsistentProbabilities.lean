module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Bilkova, Sabine Frittella, Daniil
   Kozhemiachenko, Ondrej Majer, "Two-layered logics for paraconsistent probabilities",
   arXiv:2303.04565, https://arxiv.org/abs/2303.04565, DOI:
   https://doi.org/10.1007/978-3-031-39784-4_7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.BelnapBilattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Paraconsistent Probabilities over Belnap–Dunn Logic

This module formalizes the syntax and set semantics of Belnap–Dunn logic $\mathsf{BD}$, its bridge
to `BelnapFour`, paraconsistent $\pm$-probability and four-valued probability models, and finitely
additive classical probability models over $\mathsf{BD}$ state spaces under standard Lean axioms.
The finite upset/Möbius and Tychonoff compactness classicalization theorems are proved in
`Papers.«arxiv-2303.04565».Classicalization`.

## Main declarations

- `Papers.«arxiv-2303.04565».BDForm`, `Papers.«arxiv-2303.04565».BDLit`: formulas and literals of
  $\mathcal{L}_{\mathsf{BD}}$, with `size`, `varSet`, `vars`, `lits`, and `subformulas`.
- `Papers.«arxiv-2303.04565».BDModel`, `Papers.«arxiv-2303.04565».BDValidSequent`,
  `Papers.«arxiv-2303.04565».BDValidEquiv`, `Papers.«arxiv-2303.04565».canonicalBDModel`: set
  semantics of $\mathsf{BD}$, evaluation into `BelnapFour`, conflation duality, and canonical
  truth-table model.
- `Papers.«arxiv-2303.04565».BDPMProbModel`, `Papers.«arxiv-2303.04565».BDFourProbModel`,
  `Papers.«arxiv-2303.04565».ClassicalBDProbModel`: $\pm$-probability models, four-valued
  probability models, and finitely additive classical probability models over $\mathsf{BD}$,
  together with `ClassicalBDProbModel.toBDPMProbModel`, `ClassicalBDProbModel.toBDFourProbModel`,
  and `ClassicalBDProbModel.ofFinWeight`.

## Source correspondence

All declarations correspond to Section 2 (`\label{sec:probabilities}`) of `arXiv:2303.04565`:

- Grammar and conventions: `BDForm`, `BDLit`, `BDForm.size`, `BDForm.varSet`, `BDForm.vars`,
  `BDForm.lits`, `BDForm.subformulas`.
- Set semantics (`\label{def:BDframesemantics}`) and conflation (`\label{lemma:conflation}`):
  `BDModel`, `BDModel.SatPos`, `BDModel.SatNeg`, `BDModel.extPos`, `BDModel.extNeg`,
  `BDModel.evalBelnap`, `BDModel.ValidSequent`, `BDValidSequent`, `BDValidEquiv`,
  `BDModel.conflate`, `canonicalBDModel`, `bdValidSequent_iff_canonical`,
  `not_forall_extPos_eq_univ`, `not_forall_extPos_eq_empty`.
- $\pm$-probabilities (`\label{def:measuredmodel}`), four-valued probabilities
  (`\label{def:4model}`), and classical probability models (`\label{rem:classicality}`):
  `BDModel.extPureBel`, `BDModel.extPureDisbel`, `BDModel.extConfl`, `BDModel.extUncert`,
  `BDPMProbModel`, `BDFourProbModel`, `ClassicalBDProbModel`.

## Formalization notes

- In `\label{def:4model}`, condition `BCmon` has a typographical variable mismatch `\psi` for
  `\chi` on the right-hand side; `BDFourProbModel.bcMon` uses `\chi` matching `\phi \vdash \chi`.
-/

@[expose] public section

namespace Papers.arxiv_2303_04565

/-! ### 1. Syntax of Belnap–Dunn Formulas -/

/-- Formulas of the Belnap–Dunn propositional language $\mathcal{L}_{\mathsf{BD}}$. -/
inductive BDForm (V : Type*) : Type _
  /-- Propositional variable $p$. -/
  | var : V → BDForm V
  /-- De Morgan negation $\neg\varphi$. -/
  | neg : BDForm V → BDForm V
  /-- Conjunction $\varphi \wedge \psi$. -/
  | conj : BDForm V → BDForm V → BDForm V
  /-- Disjunction $\varphi \vee \psi$. -/
  | disj : BDForm V → BDForm V → BDForm V
  deriving DecidableEq, Repr

/-- Literals (positive variables $p$ or negated variables $\neg p$) over $V$. -/
inductive BDLit (V : Type*) : Type _
  /-- Positive literal $p$. -/
  | pos (p : V) : BDLit V
  /-- Negative literal $\neg p$. -/
  | neg (p : V) : BDLit V
  deriving DecidableEq, Repr

namespace BDForm

variable {V : Type*}

/-- Syntactic symbol count of a Belnap–Dunn formula. -/
def size : BDForm V → ℕ
  | .var _ => 1
  | .neg φ => φ.size + 1
  | .conj φ ψ => φ.size + ψ.size + 1
  | .disj φ ψ => φ.size + ψ.size + 1

/-- Size of `BDForm.var p`. -/
@[simp, grind =] lemma size_var (p : V) : (var p).size = 1 := rfl
/-- Size of `BDForm.neg φ`. -/
@[simp, grind =] lemma size_neg (φ : BDForm V) : φ.neg.size = φ.size + 1 := rfl
/-- Size of `BDForm.conj φ ψ`. -/
@[simp, grind =] lemma size_conj (φ ψ : BDForm V) : (φ.conj ψ).size = φ.size + ψ.size + 1 := rfl
/-- Size of `BDForm.disj φ ψ`. -/
@[simp, grind =] lemma size_disj (φ ψ : BDForm V) : (φ.disj ψ).size = φ.size + ψ.size + 1 := rfl

/-- Every Belnap–Dunn formula has size at least $1$. -/
theorem one_le_size (φ : BDForm V) : 1 ≤ φ.size := by cases φ <;> simp

/-- Set of propositional variables occurring in a Belnap–Dunn formula. -/
def varSet : BDForm V → Set V
  | .var p => {p}
  | .neg φ => φ.varSet
  | .conj φ ψ => φ.varSet ∪ ψ.varSet
  | .disj φ ψ => φ.varSet ∪ ψ.varSet

/-- Variables occurring in `BDForm.var p`. -/
@[simp, grind =] lemma varSet_var (p : V) : (var p).varSet = {p} := rfl
/-- Variables occurring in `BDForm.neg φ`. -/
@[simp, grind =] lemma varSet_neg (φ : BDForm V) : φ.neg.varSet = φ.varSet := rfl
/-- Variables occurring in `BDForm.conj φ ψ`. -/
@[simp, grind =] lemma varSet_conj (φ ψ : BDForm V) : (φ.conj ψ).varSet = φ.varSet ∪ ψ.varSet := rfl
/-- Variables occurring in `BDForm.disj φ ψ`. -/
@[simp, grind =] lemma varSet_disj (φ ψ : BDForm V) : (φ.disj ψ).varSet = φ.varSet ∪ ψ.varSet := rfl

/-- Every Belnap–Dunn formula contains at least one propositional variable. -/
theorem varSet_nonempty (φ : BDForm V) : φ.varSet.Nonempty := by
  induction φ with
  | var p => exact ⟨p, rfl⟩
  | neg _ ih => exact ih
  | conj _ _ ih _ => exact ih.mono Set.subset_union_left
  | disj _ _ ih _ => exact ih.mono Set.subset_union_left

/-- Finite set of propositional variables occurring in a Belnap–Dunn formula. -/
def vars [DecidableEq V] : BDForm V → Finset V
  | .var p => {p}
  | .neg φ => φ.vars
  | .conj φ ψ => φ.vars ∪ ψ.vars
  | .disj φ ψ => φ.vars ∪ ψ.vars

/-- Finite variable set of `BDForm.var p`. -/
@[simp, grind =] lemma vars_var [DecidableEq V] (p : V) : (var p).vars = {p} := rfl
/-- Finite variable set of `BDForm.neg φ`. -/
@[simp, grind =] lemma vars_neg [DecidableEq V] (φ : BDForm V) : φ.neg.vars = φ.vars := rfl
/-- Finite variable set of `BDForm.conj φ ψ`. -/
@[simp, grind =] lemma vars_conj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.conj ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Finite variable set of `BDForm.disj φ ψ`. -/
@[simp, grind =] lemma vars_disj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.disj ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Coercing `BDForm.vars` to `Set V` recovers `BDForm.varSet`. -/
@[simp, grind =] theorem coe_vars [DecidableEq V] (φ : BDForm V) : (φ.vars : Set V) = φ.varSet := by
  induction φ <;> simp [*]
/-- Membership in `BDForm.vars` is equivalent to membership in `BDForm.varSet`. -/
@[simp, grind =] theorem mem_vars_iff [DecidableEq V] {φ : BDForm V} {p : V} :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by rw [← Finset.mem_coe, coe_vars]

/-- Finite set of literals occurring in a Belnap–Dunn formula. -/
def lits [DecidableEq V] : BDForm V → Finset (BDLit V)
  | .var p => {.pos p}
  | .neg (.var p) => {.pos p, .neg p}
  | .neg φ => φ.lits
  | .conj φ ψ => φ.lits ∪ ψ.lits
  | .disj φ ψ => φ.lits ∪ ψ.lits

/-- Literals of `BDForm.var p`. -/
@[simp, grind =] lemma lits_var [DecidableEq V] (p : V) : (var p).lits = {.pos p} := rfl
/-- Literals of `(BDForm.var p).neg`. -/
@[simp, grind =] lemma lits_neg_var [DecidableEq V] (p : V) :
    (var p).neg.lits = {.pos p, .neg p} := rfl
/-- Literals of `φ.conj ψ`. -/
@[simp, grind =] lemma lits_conj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.conj ψ).lits = φ.lits ∪ ψ.lits := rfl
/-- Literals of `φ.disj ψ`. -/
@[simp, grind =] lemma lits_disj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.disj ψ).lits = φ.lits ∪ ψ.lits := rfl

/-- Finite set of all subformulas of a Belnap–Dunn formula. -/
def subformulas [DecidableEq V] : BDForm V → Finset (BDForm V)
  | .var p => {.var p}
  | .neg φ => insert (.neg φ) φ.subformulas
  | .conj φ ψ => insert (.conj φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .disj φ ψ => insert (.disj φ ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Subformulas of `BDForm.var p`. -/
@[simp, grind =] lemma subformulas_var [DecidableEq V] (p : V) : (var p).subformulas = {var p} :=
  rfl
/-- Subformulas of `BDForm.neg φ`. -/
@[simp, grind =] lemma subformulas_neg [DecidableEq V] (φ : BDForm V) :
    φ.neg.subformulas = insert φ.neg φ.subformulas := rfl
/-- Subformulas of `BDForm.conj φ ψ`. -/
@[simp, grind =] lemma subformulas_conj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.conj ψ).subformulas = insert (φ.conj ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
/-- Subformulas of `BDForm.disj φ ψ`. -/
@[simp, grind =] lemma subformulas_disj [DecidableEq V] (φ ψ : BDForm V) :
    (φ.disj ψ).subformulas = insert (φ.disj ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
/-- Every formula belongs to its own `subformulas` set. -/
@[simp] theorem self_mem_subformulas [DecidableEq V] (φ : BDForm V) : φ ∈ φ.subformulas := by
  cases φ <;> simp

end BDForm

/-! ### 2. Set Semantics of Belnap–Dunn Logic -/

/-- A Belnap–Dunn set-semantics model $\mathfrak{M} = \langle W, v^+, v^-\rangle$ over a nonempty
state space $W$. -/
structure BDModel (V : Type*) (W : Type*) [Nonempty W] where
  /-- Positive variable valuation $v^+ : V \to \mathcal{P}(W)$. -/
  valPos : V → Set W
  /-- Negative variable valuation $v^- : V \to \mathcal{P}(W)$. -/
  valNeg : V → Set W

namespace BDModel

section Semantics

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Mutual positive ($w \vDash^+ \varphi$) and negative ($w \vDash^- \varphi$) satisfaction. -/
def satPair (M : BDModel V W) (w : W) : BDForm V → Prop × Prop
  | .var p => (w ∈ M.valPos p, w ∈ M.valNeg p)
  | .neg φ => ((M.satPair w φ).2, (M.satPair w φ).1)
  | .conj φ ψ => ((M.satPair w φ).1 ∧ (M.satPair w ψ).1, (M.satPair w φ).2 ∨ (M.satPair w ψ).2)
  | .disj φ ψ => ((M.satPair w φ).1 ∨ (M.satPair w ψ).1, (M.satPair w φ).2 ∧ (M.satPair w ψ).2)

/-- Positive satisfaction relation $w \vDash^+ \varphi$. -/
def SatPos (M : BDModel V W) (w : W) (φ : BDForm V) : Prop := (M.satPair w φ).1
/-- Negative satisfaction relation $w \vDash^- \varphi$. -/
def SatNeg (M : BDModel V W) (w : W) (φ : BDForm V) : Prop := (M.satPair w φ).2

/-- Definitional unfolding of `BDModel.SatPos`. -/
lemma satPos_def (M : BDModel V W) (w : W) (φ : BDForm V) : M.SatPos w φ = (M.satPair w φ).1 := rfl
/-- Definitional unfolding of `BDModel.SatNeg`. -/
lemma satNeg_def (M : BDModel V W) (w : W) (φ : BDForm V) : M.SatNeg w φ = (M.satPair w φ).2 := rfl
/-- Positive satisfaction of a variable. -/
@[simp, grind =] lemma satPos_var (M : BDModel V W) (w : W) (p : V) :
    M.SatPos w (.var p) ↔ w ∈ M.valPos p := Iff.rfl
/-- Negative satisfaction of a variable. -/
@[simp, grind =] lemma satNeg_var (M : BDModel V W) (w : W) (p : V) :
    M.SatNeg w (.var p) ↔ w ∈ M.valNeg p := Iff.rfl
/-- Positive satisfaction of a negation. -/
@[simp, grind =] lemma satPos_neg (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.SatPos w φ.neg ↔ M.SatNeg w φ := Iff.rfl
/-- Negative satisfaction of a negation. -/
@[simp, grind =] lemma satNeg_neg (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.SatNeg w φ.neg ↔ M.SatPos w φ := Iff.rfl
/-- Positive satisfaction of a conjunction. -/
@[simp, grind =] lemma satPos_conj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.SatPos w (φ.conj ψ) ↔ M.SatPos w φ ∧ M.SatPos w ψ := Iff.rfl
/-- Negative satisfaction of a conjunction. -/
@[simp, grind =] lemma satNeg_conj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.SatNeg w (φ.conj ψ) ↔ M.SatNeg w φ ∨ M.SatNeg w ψ := Iff.rfl
/-- Positive satisfaction of a disjunction. -/
@[simp, grind =] lemma satPos_disj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.SatPos w (φ.disj ψ) ↔ M.SatPos w φ ∨ M.SatPos w ψ := Iff.rfl
/-- Negative satisfaction of a disjunction. -/
@[simp, grind =] lemma satNeg_disj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.SatNeg w (φ.disj ψ) ↔ M.SatNeg w φ ∧ M.SatNeg w ψ := Iff.rfl

/-- Positive extension $|\varphi|^+ = \{w \in W \mid w \vDash^+ \varphi\}$. -/
def extPos (M : BDModel V W) (φ : BDForm V) : Set W := {w | M.SatPos w φ}
/-- Negative extension $|\varphi|^- = \{w \in W \mid w \vDash^- \varphi\}$. -/
def extNeg (M : BDModel V W) (φ : BDForm V) : Set W := {w | M.SatNeg w φ}
/-- Definitional unfolding of `BDModel.extPos`. -/
lemma extPos_def (M : BDModel V W) (φ : BDForm V) : M.extPos φ = {w | M.SatPos w φ} := rfl
/-- Definitional unfolding of `BDModel.extNeg`. -/
lemma extNeg_def (M : BDModel V W) (φ : BDForm V) : M.extNeg φ = {w | M.SatNeg w φ} := rfl
/-- Membership in `BDModel.extPos`. -/
@[simp, grind =] lemma mem_extPos_iff (M : BDModel V W) (φ : BDForm V) (w : W) :
    w ∈ M.extPos φ ↔ M.SatPos w φ := Iff.rfl
/-- Membership in `BDModel.extNeg`. -/
@[simp, grind =] lemma mem_extNeg_iff (M : BDModel V W) (φ : BDForm V) (w : W) :
    w ∈ M.extNeg φ ↔ M.SatNeg w φ := Iff.rfl
/-- Positive extension of a variable. -/
@[simp, grind =] theorem extPos_var (M : BDModel V W) (p : V) :
    M.extPos (.var p) = M.valPos p := rfl
/-- Negative extension of a variable. -/
@[simp, grind =] theorem extNeg_var (M : BDModel V W) (p : V) :
    M.extNeg (.var p) = M.valNeg p := rfl
/-- Positive extension of a negation. -/
@[simp, grind =] theorem extPos_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPos φ.neg = M.extNeg φ := rfl
/-- Negative extension of a negation. -/
@[simp, grind =] theorem extNeg_neg (M : BDModel V W) (φ : BDForm V) :
    M.extNeg φ.neg = M.extPos φ := rfl
/-- Positive extension of a conjunction. -/
@[simp, grind =] theorem extPos_conj (M : BDModel V W) (φ ψ : BDForm V) :
    M.extPos (φ.conj ψ) = M.extPos φ ∩ M.extPos ψ := rfl
/-- Negative extension of a conjunction. -/
@[simp, grind =] theorem extNeg_conj (M : BDModel V W) (φ ψ : BDForm V) :
    M.extNeg (φ.conj ψ) = M.extNeg φ ∪ M.extNeg ψ := rfl
/-- Positive extension of a disjunction. -/
@[simp, grind =] theorem extPos_disj (M : BDModel V W) (φ ψ : BDForm V) :
    M.extPos (φ.disj ψ) = M.extPos φ ∪ M.extPos ψ := rfl
/-- Negative extension of a disjunction. -/
@[simp, grind =] theorem extNeg_disj (M : BDModel V W) (φ ψ : BDForm V) :
    M.extNeg (φ.disj ψ) = M.extNeg φ ∩ M.extNeg ψ := rfl

/-- Four-valued evaluation of $\varphi$ at state $w$ into `BelnapFour`. -/
noncomputable def evalBelnap (M : BDModel V W) (w : W) (φ : BDForm V) : BelnapFour :=
  by classical exact BelnapFour.ofBool (decide (M.SatPos w φ)) (decide (M.SatNeg w φ))
/-- Boolean support pair of `BDModel.evalBelnap`. -/
@[simp, grind =] theorem toBoolPair_evalBelnap (M : BDModel V W) (w : W) (φ : BDForm V) :
    BelnapFour.toBoolPair (M.evalBelnap w φ) =
      by classical exact (decide (M.SatPos w φ), decide (M.SatNeg w φ)) := by
  classical simp [evalBelnap]
/-- `BDModel.evalBelnap` is designated iff $w \vDash^+ \varphi$. -/
@[grind =] theorem isDesignated_evalBelnap_iff (M : BDModel V W) (w : W) (φ : BDForm V) :
    (M.evalBelnap w φ).IsDesignated ↔ M.SatPos w φ := by
  classical simp [evalBelnap]
/-- `BDModel.evalBelnap` maps syntactic negation to `BelnapFour.neg`. -/
@[simp, grind =] theorem evalBelnap_neg (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.evalBelnap w φ.neg = BelnapFour.neg (M.evalBelnap w φ) := by
  classical exact BelnapFour.equivBoolProd.injective (by simp)
/-- `BDModel.evalBelnap` maps syntactic conjunction to `⊓` in `BelnapFour`. -/
@[simp, grind =] theorem evalBelnap_conj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.evalBelnap w (φ.conj ψ) = M.evalBelnap w φ ⊓ M.evalBelnap w ψ := by
  classical exact BelnapFour.equivBoolProd.injective (by simp [Bool.decide_and, Bool.decide_or])
/-- `BDModel.evalBelnap` maps syntactic disjunction to `⊔` in `BelnapFour`. -/
@[simp, grind =] theorem evalBelnap_disj (M : BDModel V W) (w : W) (φ ψ : BDForm V) :
    M.evalBelnap w (φ.disj ψ) = M.evalBelnap w φ ⊔ M.evalBelnap w ψ := by
  classical exact BelnapFour.equivBoolProd.injective (by simp [Bool.decide_or, Bool.decide_and])

/-- Validity of a sequent $\varphi \vdash \chi$ on a Belnap–Dunn model $\mathfrak{M}$. -/
def ValidSequent (M : BDModel V W) (φ χ : BDForm V) : Prop :=
  M.extPos φ ⊆ M.extPos χ ∧ M.extNeg χ ⊆ M.extNeg φ
/-- Definitional unfolding of `BDModel.ValidSequent`. -/
@[grind =] theorem validSequent_iff (M : BDModel V W) (φ χ : BDForm V) :
    M.ValidSequent φ χ ↔ M.extPos φ ⊆ M.extPos χ ∧ M.extNeg χ ⊆ M.extNeg φ := Iff.rfl

/-- Conflation dual $\mathfrak{M}^*$ swapping $(v^-(p))^c$ and $(v^+(p))^c$. -/
def conflate (M : BDModel V W) : BDModel V W where
  valPos p := (M.valNeg p)ᶜ
  valNeg p := (M.valPos p)ᶜ
/-- Positive valuation of `BDModel.conflate`. -/
@[simp, grind =] lemma conflate_valPos (M : BDModel V W) (p : V) :
    M.conflate.valPos p = (M.valNeg p)ᶜ := rfl
/-- Negative valuation of `BDModel.conflate`. -/
@[simp, grind =] lemma conflate_valNeg (M : BDModel V W) (p : V) :
    M.conflate.valNeg p = (M.valPos p)ᶜ := rfl
private theorem conflate_extPos_and_extNeg (M : BDModel V W) (φ : BDForm V) :
    M.conflate.extPos φ = (M.extNeg φ)ᶜ ∧ M.conflate.extNeg φ = (M.extPos φ)ᶜ := by
  induction φ with
  | var _ => exact ⟨rfl, rfl⟩
  | neg _ ih => exact ih.symm
  | conj _ _ ihφ ihψ => simp [ihφ.1, ihφ.2, ihψ.1, ihψ.2]
  | disj _ _ ihφ ihψ => simp [ihφ.1, ihφ.2, ihψ.1, ihψ.2]
/-- Positive extension in the conflated model equals `(M.extNeg φ)ᶜ`. -/
@[simp, grind =] theorem conflate_extPos (M : BDModel V W) (φ : BDForm V) :
    M.conflate.extPos φ = (M.extNeg φ)ᶜ := (conflate_extPos_and_extNeg M φ).1
/-- Negative extension in the conflated model equals `(M.extPos φ)ᶜ`. -/
@[simp, grind =] theorem conflate_extNeg (M : BDModel V W) (φ : BDForm V) :
    M.conflate.extNeg φ = (M.extPos φ)ᶜ := (conflate_extPos_and_extNeg M φ).2

end Semantics

/-- Coincidence lemma across state spaces for valuations agreeing on `φ.varSet`. -/
theorem sat_congr_on_varSet {V : Type*} {W₁ : Type*} {W₂ : Type*} [Nonempty W₁] [Nonempty W₂]
    {M₁ : BDModel V W₁} {M₂ : BDModel V W₂} {w₁ : W₁} {w₂ : W₂} {φ : BDForm V}
    (hpos : ∀ p ∈ φ.varSet, w₁ ∈ M₁.valPos p ↔ w₂ ∈ M₂.valPos p)
    (hneg : ∀ p ∈ φ.varSet, w₁ ∈ M₁.valNeg p ↔ w₂ ∈ M₂.valNeg p) :
    (M₁.SatPos w₁ φ ↔ M₂.SatPos w₂ φ) ∧ (M₁.SatNeg w₁ φ ↔ M₂.SatNeg w₂ φ) := by
  induction φ with
  | var p => exact ⟨hpos p rfl, hneg p rfl⟩
  | neg _ ih => exact (ih hpos hneg).symm
  | conj _ _ ihφ ihψ =>
    have hφ := ihφ (fun p hp ↦ hpos p (Or.inl hp)) (fun p hp ↦ hneg p (Or.inl hp))
    have hψ := ihψ (fun p hp ↦ hpos p (Or.inr hp)) (fun p hp ↦ hneg p (Or.inr hp))
    exact ⟨and_congr hφ.1 hψ.1, or_congr hφ.2 hψ.2⟩
  | disj _ _ ihφ ihψ =>
    have hφ := ihφ (fun p hp ↦ hpos p (Or.inl hp)) (fun p hp ↦ hneg p (Or.inl hp))
    have hψ := ihψ (fun p hp ↦ hpos p (Or.inr hp)) (fun p hp ↦ hneg p (Or.inr hp))
    exact ⟨or_congr hφ.1 hψ.1, and_congr hφ.2 hψ.2⟩

end BDModel

section Validity

universe u w

/-- A sequent $\varphi \vdash \chi$ is $\mathsf{BD}$-valid iff it holds on every model. -/
def BDValidSequent {V : Type u} (φ χ : BDForm V) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : BDModel V W), M.ValidSequent φ χ
/-- Definitional unfolding of `BDValidSequent`. -/
theorem bdValidSequent_def {V : Type u} (φ χ : BDForm V) :
    BDValidSequent φ χ ↔ ∀ (W : Type u) [Nonempty W] (M : BDModel V W), M.ValidSequent φ χ :=
  Iff.rfl
/-- Mutual $\mathsf{BD}$-entailment ($\varphi \dashv\vdash \chi$ is $\mathsf{BD}$-valid). -/
def BDValidEquiv {V : Type u} (φ χ : BDForm V) : Prop := BDValidSequent φ χ ∧ BDValidSequent χ φ
/-- Definitional unfolding of `BDValidEquiv`. -/
@[grind =] theorem bdValidEquiv_def {V : Type u} (φ χ : BDForm V) :
    BDValidEquiv φ χ ↔ BDValidSequent φ χ ∧ BDValidSequent χ φ := Iff.rfl

/-- By conflation duality, $\varphi \vdash \chi$ is $\mathsf{BD}$-valid iff
$|\varphi|^+ \subseteq |\chi|^+$ holds in every model. -/
theorem bdValidSequent_iff_forall_extPos_subset {V : Type u} (φ χ : BDForm V) :
    BDValidSequent φ χ ↔
      ∀ (W : Type u) [Nonempty W] (M : BDModel V W), M.extPos φ ⊆ M.extPos χ := by
  refine ⟨fun h W _ M ↦ (h W M).1, fun h W _ M ↦ ⟨h W M, ?_⟩⟩
  have hc : M.conflate.extPos φ ⊆ M.conflate.extPos χ := h W M.conflate
  rwa [M.conflate_extPos, M.conflate_extPos, Set.compl_subset_compl] at hc

/-- Canonical truth-table Belnap–Dunn model on $V \to \mathrm{Bool} \times \mathrm{Bool}$. -/
def canonicalBDModel (V : Type u) : BDModel V (V → Bool × Bool) where
  valPos p := {v | (v p).1 = true}
  valNeg p := {v | (v p).2 = true}
/-- Positive valuation in `canonicalBDModel`. -/
@[simp, grind =] lemma canonicalBDModel_valPos (V : Type u) (p : V) :
    (canonicalBDModel V).valPos p = {v | (v p).1 = true} := rfl
/-- Negative valuation in `canonicalBDModel`. -/
@[simp, grind =] lemma canonicalBDModel_valNeg (V : Type u) (p : V) :
    (canonicalBDModel V).valNeg p = {v | (v p).2 = true} := rfl

/-- Evaluation map from any Belnap–Dunn model into `canonicalBDModel V`. -/
noncomputable def BDModel.toCanonical {V : Type u} {W : Type w} [Nonempty W]
    (M : BDModel V W) (x : W) : V → Bool × Bool :=
  by classical exact fun p ↦ (decide (x ∈ M.valPos p), decide (x ∈ M.valNeg p))

private theorem sat_canonical_toCanonical {V : Type u} {W : Type w} [Nonempty W]
    (M : BDModel V W) (x : W) (φ : BDForm V) :
    ((canonicalBDModel V).SatPos (M.toCanonical x) φ ↔ M.SatPos x φ) ∧
      ((canonicalBDModel V).SatNeg (M.toCanonical x) φ ↔ M.SatNeg x φ) := by
  apply BDModel.sat_congr_on_varSet <;> (intro p _; classical simp [BDModel.toCanonical])

/-- $\varphi \vdash \chi$ is $\mathsf{BD}$-valid iff $|\varphi|^+ \subseteq |\chi|^+$ in
`canonicalBDModel V`. -/
theorem bdValidSequent_iff_canonical {V : Type u} (φ χ : BDForm V) :
    BDValidSequent φ χ ↔ (canonicalBDModel V).extPos φ ⊆ (canonicalBDModel V).extPos χ := by
  rw [bdValidSequent_iff_forall_extPos_subset]
  exact ⟨fun h ↦ h (V → Bool × Bool) (canonicalBDModel V), fun h W _ M x hx ↦
    (sat_canonical_toCanonical M x χ).1.mp (h ((sat_canonical_toCanonical M x φ).1.mpr hx))⟩

/-- Universe-polymorphic sequent validity across any state universe `Type w`. -/
theorem BDValidSequent.validSequent {V : Type u} {W : Type w} [Nonempty W] {φ χ : BDForm V}
    (h : BDValidSequent φ χ) (M : BDModel V W) : M.ValidSequent φ χ := by
  have hcan := h (V → Bool × Bool) (canonicalBDModel V)
  exact ⟨fun x hx ↦ (sat_canonical_toCanonical M x χ).1.mp
      (hcan.1 ((sat_canonical_toCanonical M x φ).1.mpr hx)),
    fun x hx ↦ (sat_canonical_toCanonical M x φ).2.mp
      (hcan.2 ((sat_canonical_toCanonical M x χ).2.mpr hx))⟩

/-- Universe-polymorphic extension equality for `BDValidEquiv`. -/
theorem BDValidEquiv.ext_eq {V : Type u} {W : Type w} [Nonempty W] {φ χ : BDForm V}
    (h : BDValidEquiv φ χ) (M : BDModel V W) :
    M.extPos φ = M.extPos χ ∧ M.extNeg φ = M.extNeg χ :=
  ⟨Set.Subset.antisymm (h.1.validSequent M).1 (h.2.validSequent M).1,
    Set.Subset.antisymm (h.2.validSequent M).2 (h.1.validSequent M).2⟩

/-- Reflexivity of `BDValidSequent`. -/
@[simp] theorem bdValidSequent_refl {V : Type u} (φ : BDForm V) : BDValidSequent φ φ :=
  fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩
/-- Transitivity of `BDValidSequent`. -/
theorem BDValidSequent.trans {V : Type u} {φ ψ χ : BDForm V}
    (h₁ : BDValidSequent φ ψ) (h₂ : BDValidSequent ψ χ) : BDValidSequent φ χ :=
  fun W _ M ↦ ⟨(h₁ W M).1.trans (h₂ W M).1, (h₂ W M).2.trans (h₁ W M).2⟩
/-- Reflexivity of `BDValidEquiv`. -/
theorem bdValidEquiv_refl {V : Type u} (φ : BDForm V) : BDValidEquiv φ φ :=
  ⟨bdValidSequent_refl φ, bdValidSequent_refl φ⟩
/-- Symmetry of `BDValidEquiv`. -/
theorem BDValidEquiv.symm {V : Type u} {φ χ : BDForm V} (h : BDValidEquiv φ χ) :
    BDValidEquiv χ φ := ⟨h.2, h.1⟩
/-- Double negation equivalence $\neg\neg\varphi \dashv\vdash \varphi$. -/
theorem bdValidEquiv_neg_neg {V : Type u} (φ : BDForm V) : BDValidEquiv φ.neg.neg φ :=
  ⟨fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩
/-- De Morgan equivalence $\neg(\varphi \wedge \psi) \dashv\vdash \neg\varphi \vee \neg\psi$. -/
theorem bdValidEquiv_neg_conj {V : Type u} (φ ψ : BDForm V) :
    BDValidEquiv (φ.conj ψ).neg (φ.neg.disj ψ.neg) :=
  ⟨fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩
/-- De Morgan equivalence $\neg(\varphi \vee \psi) \dashv\vdash \neg\varphi \wedge \neg\psi$. -/
theorem bdValidEquiv_neg_disj {V : Type u} (φ ψ : BDForm V) :
    BDValidEquiv (φ.disj ψ).neg (φ.neg.conj ψ.neg) :=
  ⟨fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun _ _ _ ↦ ⟨Set.Subset.rfl, Set.Subset.rfl⟩⟩
/-- Left conjunction elimination $\varphi \wedge \psi \vdash \varphi$. -/
theorem bdValidSequent_conj_left {V : Type u} (φ ψ : BDForm V) :
    BDValidSequent (φ.conj ψ) φ := fun _ _ _ ↦ ⟨by simp, by simp⟩
/-- Right conjunction elimination $\varphi \wedge \psi \vdash \psi$. -/
theorem bdValidSequent_conj_right {V : Type u} (φ ψ : BDForm V) :
    BDValidSequent (φ.conj ψ) ψ := fun _ _ _ ↦ ⟨by simp, by simp⟩
/-- Left disjunction introduction $\varphi \vdash \varphi \vee \psi$. -/
theorem bdValidSequent_disj_left {V : Type u} (φ ψ : BDForm V) :
    BDValidSequent φ (φ.disj ψ) := fun _ _ _ ↦ ⟨by simp, by simp⟩
/-- Right disjunction introduction $\psi \vdash \varphi \vee \psi$. -/
theorem bdValidSequent_disj_right {V : Type u} (φ ψ : BDForm V) :
    BDValidSequent ψ (φ.disj ψ) := fun _ _ _ ↦ ⟨by simp, by simp⟩
/-- Commutativity of conjunction $\varphi \wedge \psi \dashv\vdash \psi \wedge \varphi$. -/
theorem bdValidEquiv_comm_conj {V : Type u} (φ ψ : BDForm V) :
    BDValidEquiv (φ.conj ψ) (ψ.conj φ) := by
  refine ⟨fun _ _ _ ↦ ⟨?_, ?_⟩, fun _ _ _ ↦ ⟨?_, ?_⟩⟩ <;> simp [Set.inter_comm, Set.union_comm]
/-- Commutativity of disjunction $\varphi \vee \psi \dashv\vdash \psi \vee \varphi$. -/
theorem bdValidEquiv_comm_disj {V : Type u} (φ ψ : BDForm V) :
    BDValidEquiv (φ.disj ψ) (ψ.disj φ) := by
  refine ⟨fun _ _ _ ↦ ⟨?_, ?_⟩, fun _ _ _ ↦ ⟨?_, ?_⟩⟩ <;> simp [Set.union_comm, Set.inter_comm]

private theorem allNeither_not_sat {V : Type u} {W : Type w} [Nonempty W] (w₀ : W)
    (φ : BDForm V) :
    ¬(BDModel.mk (fun _ : V ↦ (∅ : Set W)) (fun _ ↦ ∅)).SatPos w₀ φ ∧
      ¬(BDModel.mk (fun _ : V ↦ (∅ : Set W)) (fun _ ↦ ∅)).SatNeg w₀ φ := by
  induction φ with
  | var _ => simp
  | neg _ ih => exact ih.symm
  | conj _ _ ihφ ihψ => simp [ihφ.1, ihφ.2, ihψ.2]
  | disj _ _ ihφ ihψ => simp [ihφ.1, ihψ.1, ihφ.2]

private theorem allBoth_sat {V : Type u} {W : Type w} [Nonempty W] (w₀ : W) (φ : BDForm V) :
    (BDModel.mk (fun _ : V ↦ (Set.univ : Set W)) (fun _ ↦ Set.univ)).SatPos w₀ φ ∧
      (BDModel.mk (fun _ : V ↦ (Set.univ : Set W)) (fun _ ↦ Set.univ)).SatNeg w₀ φ := by
  induction φ with
  | var _ => simp
  | neg _ ih => exact ih.symm
  | conj _ _ ihφ ihψ => simp [ihφ.1, ihψ.1, ihφ.2]
  | disj _ _ ihφ ihψ => simp [ihφ.1, ihφ.2, ihψ.2]

/-- No formula in $\mathcal{L}_{\mathsf{BD}}$ is universally positively true across all models. -/
theorem not_forall_extPos_eq_univ {V : Type u} (φ : BDForm V) :
    ¬∀ (W : Type u) [Nonempty W] (M : BDModel V W), M.extPos φ = Set.univ := fun h ↦ by
  have hmem : PUnit.unit ∈ (BDModel.mk (fun _ : V ↦ (∅ : Set PUnit)) (fun _ ↦ ∅)).extPos φ := by
    rw [h PUnit ⟨fun _ ↦ ∅, fun _ ↦ ∅⟩]; trivial
  exact (allNeither_not_sat PUnit.unit φ).1 hmem

/-- No formula in $\mathcal{L}_{\mathsf{BD}}$ is universally positively false across all models. -/
theorem not_forall_extPos_eq_empty {V : Type u} (φ : BDForm V) :
    ¬∀ (W : Type u) [Nonempty W] (M : BDModel V W), M.extPos φ = ∅ := fun h ↦ by
  have hmem : PUnit.unit ∈
      (BDModel.mk (fun _ : V ↦ (Set.univ : Set PUnit)) (fun _ ↦ Set.univ)).extPos φ :=
    (allBoth_sat PUnit.unit φ).1
  rw [h PUnit ⟨fun _ ↦ Set.univ, fun _ ↦ Set.univ⟩] at hmem; exact hmem

end Validity

/-! ### 3. Four-Valued Extensions and Paraconsistent Probability Models -/

namespace BDModel

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Pure belief extension $|\varphi|^{\mathsf{b}} = |\varphi|^+ \setminus |\varphi|^-$. -/
def extPureBel (M : BDModel V W) (φ : BDForm V) : Set W := M.extPos φ \ M.extNeg φ
/-- Pure disbelief extension $|\varphi|^{\mathsf{d}} = |\varphi|^- \setminus |\varphi|^+$. -/
def extPureDisbel (M : BDModel V W) (φ : BDForm V) : Set W := M.extNeg φ \ M.extPos φ
/-- Conflict extension $|\varphi|^{\mathsf{c}} = |\varphi|^+ \cap |\varphi|^-$. -/
def extConfl (M : BDModel V W) (φ : BDForm V) : Set W := M.extPos φ ∩ M.extNeg φ
/-- Uncertainty extension $|\varphi|^{\mathsf{u}} = W \setminus (|\varphi|^+ \cup |\varphi|^-)$. -/
def extUncert (M : BDModel V W) (φ : BDForm V) : Set W := Set.univ \ (M.extPos φ ∪ M.extNeg φ)

/-- Definitional unfolding of `BDModel.extPureBel`. -/
lemma extPureBel_def (M : BDModel V W) (φ : BDForm V) :
    M.extPureBel φ = M.extPos φ \ M.extNeg φ := rfl
/-- Definitional unfolding of `BDModel.extPureDisbel`. -/
lemma extPureDisbel_def (M : BDModel V W) (φ : BDForm V) :
    M.extPureDisbel φ = M.extNeg φ \ M.extPos φ := rfl
/-- Definitional unfolding of `BDModel.extConfl`. -/
lemma extConfl_def (M : BDModel V W) (φ : BDForm V) :
    M.extConfl φ = M.extPos φ ∩ M.extNeg φ := rfl
/-- Definitional unfolding of `BDModel.extUncert`. -/
lemma extUncert_def (M : BDModel V W) (φ : BDForm V) :
    M.extUncert φ = Set.univ \ (M.extPos φ ∪ M.extNeg φ) := rfl

/-- Membership in `BDModel.extPureBel` corresponds to `evalBelnap = .t`. -/
@[simp, grind =] theorem evalBelnap_eq_t_iff (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.evalBelnap w φ = .t ↔ w ∈ M.extPureBel φ := by
  classical rw [← BelnapFour.equivBoolProd.apply_eq_iff_eq]; simp [extPureBel]
/-- Membership in `BDModel.extPureDisbel` corresponds to `evalBelnap = .f`. -/
@[simp, grind =] theorem evalBelnap_eq_f_iff (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.evalBelnap w φ = .f ↔ w ∈ M.extPureDisbel φ := by
  classical rw [← BelnapFour.equivBoolProd.apply_eq_iff_eq]; simp [extPureDisbel, and_comm]
/-- Membership in `BDModel.extConfl` corresponds to `evalBelnap = .b`. -/
@[simp, grind =] theorem evalBelnap_eq_b_iff (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.evalBelnap w φ = .b ↔ w ∈ M.extConfl φ := by
  classical rw [← BelnapFour.equivBoolProd.apply_eq_iff_eq]; simp [extConfl]
/-- Membership in `BDModel.extUncert` corresponds to `evalBelnap = .n`. -/
@[simp, grind =] theorem evalBelnap_eq_n_iff (M : BDModel V W) (w : W) (φ : BDForm V) :
    M.evalBelnap w φ = .n ↔ w ∈ M.extUncert φ := by
  classical rw [← BelnapFour.equivBoolProd.apply_eq_iff_eq]; simp [extUncert, not_or]

/-- `extPureBel` and `extPureDisbel` are disjoint. -/
theorem disjoint_extPureBel_extPureDisbel (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extPureBel φ) (M.extPureDisbel φ) := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 h1.1
/-- `extPureBel` and `extConfl` are disjoint. -/
theorem disjoint_extPureBel_extConfl (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extPureBel φ) (M.extConfl φ) := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.2 h2.2
/-- `extPureBel` and `extUncert` are disjoint. -/
theorem disjoint_extPureBel_extUncert (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extPureBel φ) (M.extUncert φ) :=
  Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 (Or.inl h1.1)
/-- `extPureDisbel` and `extConfl` are disjoint. -/
theorem disjoint_extPureDisbel_extConfl (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extPureDisbel φ) (M.extConfl φ) := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h1.2 h2.1
/-- `extPureDisbel` and `extUncert` are disjoint. -/
theorem disjoint_extPureDisbel_extUncert (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extPureDisbel φ) (M.extUncert φ) :=
  Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 (Or.inr h1.1)
/-- `extConfl` and `extUncert` are disjoint. -/
theorem disjoint_extConfl_extUncert (M : BDModel V W) (φ : BDForm V) :
    Disjoint (M.extConfl φ) (M.extUncert φ) :=
  Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 (Or.inl h1.1)

/-- Positive extension decomposes into pure belief and conflict. -/
theorem extPos_eq_extPureBel_union_extConfl (M : BDModel V W) (φ : BDForm V) :
    M.extPos φ = M.extPureBel φ ∪ M.extConfl φ := by
  ext w; simp only [extPureBel, extConfl, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
/-- Negative extension decomposes into pure disbelief and conflict. -/
theorem extNeg_eq_extPureDisbel_union_extConfl (M : BDModel V W) (φ : BDForm V) :
    M.extNeg φ = M.extPureDisbel φ ∪ M.extConfl φ := by
  ext w; simp only [extPureDisbel, extConfl, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
/-- The four Belnapian extensions exhaust the state space $W$. -/
theorem ext_four_partition_univ (M : BDModel V W) (φ : BDForm V) :
    M.extPureBel φ ∪ M.extPureDisbel φ ∪ M.extConfl φ ∪ M.extUncert φ = Set.univ := by
  ext w
  simp only [extPureBel, extPureDisbel, extConfl, extUncert, Set.mem_union, Set.mem_sdiff,
    Set.mem_inter_iff, Set.mem_univ, iff_true]
  by_cases hp : w ∈ M.extPos φ <;> by_cases hn : w ∈ M.extNeg φ <;> tauto

/-- Pure belief of $\neg\varphi$ equals pure disbelief of $\varphi$. -/
@[simp, grind =] theorem extPureBel_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPureBel φ.neg = M.extPureDisbel φ := rfl
/-- Pure disbelief of $\neg\varphi$ equals pure belief of $\varphi$. -/
@[simp, grind =] theorem extPureDisbel_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPureDisbel φ.neg = M.extPureBel φ := rfl
/-- Conflict of $\neg\varphi$ equals conflict of $\varphi$. -/
@[simp, grind =] theorem extConfl_neg (M : BDModel V W) (φ : BDForm V) :
    M.extConfl φ.neg = M.extConfl φ := Set.inter_comm _ _
/-- Uncertainty of $\neg\varphi$ equals uncertainty of $\varphi$. -/
@[simp, grind =] theorem extUncert_neg (M : BDModel V W) (φ : BDForm V) :
    M.extUncert φ.neg = M.extUncert φ := by simp [extUncert, Set.union_comm]
/-- Pure belief of $\varphi \wedge \neg\varphi$ is empty. -/
@[simp, grind =] theorem extPureBel_conj_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPureBel (φ.conj φ.neg) = ∅ := by
  ext w; simp only [extPureBel, extPos_conj, extPos_neg, extNeg_conj, extNeg_neg, Set.mem_sdiff,
    Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false]; tauto
/-- Conflict of $\varphi \wedge \neg\varphi$ equals conflict of $\varphi$. -/
@[simp, grind =] theorem extConfl_conj_neg (M : BDModel V W) (φ : BDForm V) :
    M.extConfl (φ.conj φ.neg) = M.extConfl φ := by
  ext w; simp only [extConfl, extPos_conj, extPos_neg, extNeg_conj, extNeg_neg, Set.mem_inter_iff,
    Set.mem_union]; tauto
/-- Positive extension of $\varphi \wedge \neg\varphi$ equals conflict of $\varphi$. -/
@[grind =] theorem extPos_conj_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPos (φ.conj φ.neg) = M.extConfl φ := rfl
/-- Positive extension of $\varphi \vee \neg\varphi$ is $|\varphi|^+ \cup |\varphi|^-$. -/
@[grind =] theorem extPos_disj_neg (M : BDModel V W) (φ : BDForm V) :
    M.extPos (φ.disj φ.neg) = M.extPos φ ∪ M.extNeg φ := rfl

end BDModel

/-- A Belnap–Dunn model equipped with a $\pm$-probability $\mu : \mathcal{P}(W) \to [0, 1]$. -/
structure BDPMProbModel (V : Type*) (W : Type*) [Nonempty W] extends BDModel V W where
  /-- Set measure $\mu : \mathcal{P}(W) \to \mathbb{R}$. -/
  mu : Set W → ℝ
  /-- Range bound $\mu(X) \in [0, 1]$. -/
  mu_mem : ∀ X, mu X ∈ Set.Icc (0 : ℝ) 1
  /-- Monotonicity: $X \subseteq Y \Rightarrow \mu(X) \le \mu(Y)$. -/
  mon : ∀ {X Y}, X ⊆ Y → mu X ≤ mu Y
  /-- Negation compatibility: $\mu(|\varphi|^-) = \mu(|\neg\varphi|^+)$. -/
  neg : ∀ φ : BDForm V, mu (toBDModel.extNeg φ) = mu (toBDModel.extPos φ.neg)
  /-- Inclusion-exclusion on positive extensions. -/
  ex : ∀ φ χ : BDForm V, mu (toBDModel.extPos (φ.disj χ)) =
    mu (toBDModel.extPos φ) + mu (toBDModel.extPos χ) - mu (toBDModel.extPos (φ.conj χ))

namespace BDPMProbModel
variable {V : Type*} {W : Type*} [Nonempty W]
/-- Nonnegativity $0 \le \mu(X)$. -/
theorem mu_nonneg (M : BDPMProbModel V W) (X : Set W) : 0 ≤ M.mu X := (M.mu_mem X).1
/-- Upper bound $\mu(X) \le 1$. -/
theorem mu_le_one (M : BDPMProbModel V W) (X : Set W) : M.mu X ≤ 1 := (M.mu_mem X).2
end BDPMProbModel

/-- A Belnap–Dunn model equipped with a four-valued probability
$\mu_{\mathbf{4}} : \mathcal{P}(W) \to [0, 1]$. -/
structure BDFourProbModel (V : Type*) (W : Type*) [Nonempty W] extends BDModel V W where
  /-- Four-valued set measure $\mu_{\mathbf{4}} : \mathcal{P}(W) \to \mathbb{R}$. -/
  mu4 : Set W → ℝ
  /-- Range bound $\mu_{\mathbf{4}}(X) \in [0, 1]$. -/
  mu4_mem : ∀ X, mu4 X ∈ Set.Icc (0 : ℝ) 1
  /-- Partition normalization across the four Belnapian extensions. -/
  part : ∀ φ : BDForm V, mu4 (toBDModel.extPureBel φ) + mu4 (toBDModel.extPureDisbel φ) +
    mu4 (toBDModel.extUncert φ) + mu4 (toBDModel.extConfl φ) = 1
  /-- Pure belief of $\neg\varphi$ equals pure disbelief of $\varphi$ in measure. -/
  neg_pureBel : ∀ φ : BDForm V, mu4 (toBDModel.extPureBel φ.neg) = mu4 (toBDModel.extPureDisbel φ)
  /-- Conflict of $\neg\varphi$ equals conflict of $\varphi$ in measure. -/
  neg_confl : ∀ φ : BDForm V, mu4 (toBDModel.extConfl φ.neg) = mu4 (toBDModel.extConfl φ)
  /-- Pure belief of $\varphi \wedge \neg\varphi$ has measure $0$. -/
  contr_pureBel : ∀ φ : BDForm V, mu4 (toBDModel.extPureBel (φ.conj φ.neg)) = 0
  /-- Conflict of $\varphi \wedge \neg\varphi$ equals conflict of $\varphi$ in measure. -/
  contr_confl : ∀ φ : BDForm V, mu4 (toBDModel.extConfl (φ.conj φ.neg)) = mu4 (toBDModel.extConfl φ)
  /-- Monotonicity of belief-plus-conflict under model sequent validity $\varphi \vdash \chi$. -/
  bcMon : ∀ {φ χ : BDForm V}, toBDModel.ValidSequent φ χ →
    mu4 (toBDModel.extPureBel φ) + mu4 (toBDModel.extConfl φ) ≤
      mu4 (toBDModel.extPureBel χ) + mu4 (toBDModel.extConfl χ)
  /-- Inclusion-exclusion for belief-plus-conflict across $\varphi \wedge \psi$ and
  $\varphi \vee \psi$. -/
  bcEx : ∀ φ ψ : BDForm V,
    mu4 (toBDModel.extPureBel φ) + mu4 (toBDModel.extConfl φ) +
      mu4 (toBDModel.extPureBel ψ) + mu4 (toBDModel.extConfl ψ) =
    mu4 (toBDModel.extPureBel (φ.conj ψ)) + mu4 (toBDModel.extConfl (φ.conj ψ)) +
      mu4 (toBDModel.extPureBel (φ.disj ψ)) + mu4 (toBDModel.extConfl (φ.disj ψ))

namespace BDFourProbModel

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Nonnegativity $0 \le \mu_{\mathbf{4}}(X)$. -/
theorem mu4_nonneg (M : BDFourProbModel V W) (X : Set W) : 0 ≤ M.mu4 X := (M.mu4_mem X).1
/-- Upper bound $\mu_{\mathbf{4}}(X) \le 1$. -/
theorem mu4_le_one (M : BDFourProbModel V W) (X : Set W) : M.mu4 X ≤ 1 := (M.mu4_mem X).2

/-- Total positive belief-plus-conflict mass of $\varphi$. -/
def posMass (M : BDFourProbModel V W) (φ : BDForm V) : ℝ :=
  M.mu4 (M.extPureBel φ) + M.mu4 (M.extConfl φ)
/-- Definitional unfolding of `BDFourProbModel.posMass`. -/
@[grind =] lemma posMass_def (M : BDFourProbModel V W) (φ : BDForm V) :
    M.posMass φ = M.mu4 (M.extPureBel φ) + M.mu4 (M.extConfl φ) := rfl
/-- `posMass` lies in $[0, 1]$. -/
theorem posMass_mem_Icc (M : BDFourProbModel V W) (φ : BDForm V) :
    M.posMass φ ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := M.mu4_nonneg (M.extPureBel φ); have hd := M.mu4_nonneg (M.extPureDisbel φ)
  have hu := M.mu4_nonneg (M.extUncert φ); have hc := M.mu4_nonneg (M.extConfl φ)
  exact ⟨by linarith [M.posMass_def φ], by linarith [M.posMass_def φ, M.part φ]⟩
/-- `posMass` of $\neg\varphi$ equals pure disbelief plus conflict of $\varphi$. -/
theorem posMass_neg (M : BDFourProbModel V W) (φ : BDForm V) :
    M.posMass φ.neg = M.mu4 (M.extPureDisbel φ) + M.mu4 (M.extConfl φ) := by
  rw [posMass_def, M.neg_pureBel, M.neg_confl]
/-- `posMass` of $\varphi \wedge \neg\varphi$ equals conflict mass. -/
theorem posMass_conj_neg (M : BDFourProbModel V W) (φ : BDForm V) :
    M.posMass (φ.conj φ.neg) = M.mu4 (M.extConfl φ) := by
  rw [posMass_def, M.contr_pureBel, M.contr_confl, zero_add]
/-- `posMass` of $\varphi \vee \neg\varphi$ equals $1 - \mu_{\mathbf{4}}(|\varphi|^{\mathsf{u}})$.
-/
theorem posMass_disj_neg (M : BDFourProbModel V W) (φ : BDForm V) :
    M.posMass (φ.disj φ.neg) = 1 - M.mu4 (M.extUncert φ) := by
  have hex := M.bcEx φ φ.neg; have hneg := M.posMass_neg φ
  have hcn := M.posMass_conj_neg φ; have hp := M.part φ
  simp only [posMass_def] at hneg hcn ⊢; linarith

end BDFourProbModel

/-! ### 4. Classical Probability Models over Belnap–Dunn Spaces -/

/-- A Belnap–Dunn model equipped with a finitely additive classical probability measure $\pi$. -/
structure ClassicalBDProbModel (V : Type*) (W : Type*) [Nonempty W] extends BDModel V W where
  /-- Finitely additive probability measure $\pi : \mathcal{P}(W) \to \mathbb{R}$. -/
  prob : Set W → ℝ
  /-- Range bound $\pi(X) \in [0, 1]$. -/
  prob_mem : ∀ X, prob X ∈ Set.Icc (0 : ℝ) 1
  /-- Empty event has probability $0$. -/
  prob_empty : prob ∅ = 0
  /-- Full state space has probability $1$. -/
  prob_univ : prob Set.univ = 1
  /-- Finite additivity on disjoint subsets of $W$. -/
  prob_union_disjoint : ∀ {X Y}, Disjoint X Y → prob (X ∪ Y) = prob X + prob Y

namespace ClassicalBDProbModel

variable {V : Type*} {W : Type*} [Nonempty W]

/-- Nonnegativity $0 \le \pi(X)$. -/
theorem prob_nonneg (C : ClassicalBDProbModel V W) (X : Set W) : 0 ≤ C.prob X := (C.prob_mem X).1
/-- Upper bound $\pi(X) \le 1$. -/
theorem prob_le_one (C : ClassicalBDProbModel V W) (X : Set W) : C.prob X ≤ 1 := (C.prob_mem X).2

/-- Monotonicity of classical probability: $X \subseteq Y \Rightarrow \pi(X) \le \pi(Y)$. -/
theorem prob_mono (C : ClassicalBDProbModel V W) {X Y : Set W} (h : X ⊆ Y) :
    C.prob X ≤ C.prob Y := by
  have hd : Disjoint X (Y \ X) := disjoint_sdiff_self_right
  have hadd := C.prob_union_disjoint hd
  rw [Set.union_sdiff_cancel h] at hadd; linarith [C.prob_nonneg (Y \ X)]
/-- Complement rule $\pi(X^c) = 1 - \pi(X)$. -/
theorem prob_compl (C : ClassicalBDProbModel V W) (X : Set W) : C.prob Xᶜ = 1 - C.prob X := by
  have hd : Disjoint X Xᶜ := disjoint_compl_right
  have hadd := C.prob_union_disjoint hd; rw [Set.union_compl_self, C.prob_univ] at hadd; linarith
/-- Set-difference rule $\pi(Y \setminus X) = \pi(Y) - \pi(X \cap Y)$. -/
theorem prob_sdiff (C : ClassicalBDProbModel V W) (X Y : Set W) :
    C.prob (Y \ X) = C.prob Y - C.prob (X ∩ Y) := by
  have hd : Disjoint (X ∩ Y) (Y \ X) := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 h1.1
  have hu : (X ∩ Y) ∪ (Y \ X) = Y := by
    ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hadd := C.prob_union_disjoint hd; rw [hu] at hadd; linarith
/-- Binary inclusion-exclusion $\pi(X \cup Y) + \pi(X \cap Y) = \pi(X) + \pi(Y)$. -/
theorem prob_union_add_inter (C : ClassicalBDProbModel V W) (X Y : Set W) :
    C.prob (X ∪ Y) + C.prob (X ∩ Y) = C.prob X + C.prob Y := by
  have hd : Disjoint X (Y \ X) := disjoint_sdiff_self_right
  have h1 := C.prob_union_disjoint hd; rw [Set.union_sdiff_self, C.prob_sdiff X Y] at h1; linarith
/-- Positive extension probability decomposes into pure belief plus conflict. -/
theorem prob_extPos_eq (C : ClassicalBDProbModel V W) (φ : BDForm V) :
    C.prob (C.extPos φ) = C.prob (C.extPureBel φ) + C.prob (C.extConfl φ) := by
  rw [C.extPos_eq_extPureBel_union_extConfl φ,
    C.prob_union_disjoint (C.disjoint_extPureBel_extConfl φ)]
/-- Negative extension probability decomposes into pure disbelief plus conflict. -/
theorem prob_extNeg_eq (C : ClassicalBDProbModel V W) (φ : BDForm V) :
    C.prob (C.extNeg φ) = C.prob (C.extPureDisbel φ) + C.prob (C.extConfl φ) := by
  rw [C.extNeg_eq_extPureDisbel_union_extConfl φ,
    C.prob_union_disjoint (C.disjoint_extPureDisbel_extConfl φ)]
/-- Positive extension probability of $\varphi \vee \neg\varphi$ equals
$1 - \pi(|\varphi|^{\mathsf{u}})$. -/
theorem prob_extPos_disj_neg_eq (C : ClassicalBDProbModel V W) (φ : BDForm V) :
    C.prob (C.extPos (φ.disj φ.neg)) = 1 - C.prob (C.extUncert φ) := by
  have hd : Disjoint (C.extPos φ ∪ C.extNeg φ) (C.extUncert φ) :=
    Disjoint.union_left
      (C.extPos_eq_extPureBel_union_extConfl φ ▸ Disjoint.union_left
        (C.disjoint_extPureBel_extUncert φ) (C.disjoint_extConfl_extUncert φ))
      (C.extNeg_eq_extPureDisbel_union_extConfl φ ▸ Disjoint.union_left
        (C.disjoint_extPureDisbel_extUncert φ) (C.disjoint_extConfl_extUncert φ))
  have hu : (C.extPos φ ∪ C.extNeg φ) ∪ C.extUncert φ = Set.univ :=
    Set.union_sdiff_self.trans (Set.union_univ _)
  have hadd := C.prob_union_disjoint hd
  rw [hu, C.prob_univ, ← C.extPos_disj_neg] at hadd; linarith

/-- Every `ClassicalBDProbModel` induces a `BDPMProbModel` with $\mu = \pi$. -/
def toBDPMProbModel (C : ClassicalBDProbModel V W) : BDPMProbModel V W where
  toBDModel := C.toBDModel
  mu := C.prob
  mu_mem := by exact C.prob_mem
  mon h := by exact C.prob_mono h
  neg _ := by rfl
  ex φ χ := by
    have h := C.prob_union_add_inter (C.extPos φ) (C.extPos χ)
    simp only [BDModel.extPos_disj, BDModel.extPos_conj]; linarith
/-- Definitional unfolding of `ClassicalBDProbModel.toBDPMProbModel` measure. -/
@[simp, grind =] lemma toBDPMProbModel_mu (C : ClassicalBDProbModel V W) :
    C.toBDPMProbModel.mu = C.prob := rfl

/-- Every `ClassicalBDProbModel` induces a `BDFourProbModel` with $\mu_{\mathbf{4}} = \pi$. -/
def toBDFourProbModel (C : ClassicalBDProbModel V W) : BDFourProbModel V W where
  toBDModel := C.toBDModel
  mu4 := C.prob
  mu4_mem := by exact C.prob_mem
  part φ := by
    have h12 := C.disjoint_extPureBel_extPureDisbel φ
    have h12_3 := Disjoint.union_left (C.disjoint_extPureBel_extConfl φ)
      (C.disjoint_extPureDisbel_extConfl φ)
    have h123_4 := Disjoint.union_left
      (Disjoint.union_left (C.disjoint_extPureBel_extUncert φ)
        (C.disjoint_extPureDisbel_extUncert φ))
      (C.disjoint_extConfl_extUncert φ)
    have hu := C.prob_univ
    rw [← C.ext_four_partition_univ φ, C.prob_union_disjoint h123_4,
      C.prob_union_disjoint h12_3, C.prob_union_disjoint h12] at hu; linarith
  neg_pureBel _ := by rfl
  neg_confl φ := by rw [C.extConfl_neg]
  contr_pureBel φ := by rw [C.extPureBel_conj_neg, C.prob_empty]
  contr_confl φ := by rw [C.extConfl_conj_neg]
  bcMon h := by rw [← C.prob_extPos_eq, ← C.prob_extPos_eq]; exact C.prob_mono h.1
  bcEx φ ψ := by
    have h := C.prob_union_add_inter (C.extPos φ) (C.extPos ψ)
    have hpφ := C.prob_extPos_eq φ; have hpψ := C.prob_extPos_eq ψ
    have hpc := C.prob_extPos_eq (φ.conj ψ); have hpd := C.prob_extPos_eq (φ.disj ψ)
    simp only [BDModel.extPos_conj, BDModel.extPos_disj] at hpc hpd; linarith

/-- Definitional unfolding of `ClassicalBDProbModel.toBDFourProbModel` measure. -/
@[simp, grind =] lemma toBDFourProbModel_mu4 (C : ClassicalBDProbModel V W) :
    C.toBDFourProbModel.mu4 = C.prob := rfl

/-- Finite discrete probability distribution $w : W \to \mathbb{R}$ induces a
`ClassicalBDProbModel`. -/
noncomputable def ofFinWeight [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) : ClassicalBDProbModel V W where
  toBDModel := M
  prob X := ∑ x : W, @ite ℝ (x ∈ X) (Classical.propDecidable _) (w x) 0
  prob_mem X := by
    exact ⟨Finset.sum_nonneg fun x _ ↦ by split_ifs <;> linarith [hw_nonneg x],
      (Finset.sum_le_sum fun x _ ↦ by split_ifs <;> linarith [hw_nonneg x]).trans_eq hw_sum⟩
  prob_empty := by simp
  prob_univ := by simpa using hw_sum
  prob_union_disjoint {X Y} hXY := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxX : x ∈ X
    · have hxY : x ∉ Y := Set.disjoint_left.mp hXY hxX; simp [hxX, hxY]
    · by_cases hxY : x ∈ Y <;> simp [hxX, hxY]

/-- Definitional unfolding of `ClassicalBDProbModel.ofFinWeight` probability on an arbitrary event.
-/
theorem ofFinWeight_prob_def [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (X : Set W) :
    (ofFinWeight M w hw_nonneg hw_sum).prob X =
      ∑ x : W, @ite ℝ (x ∈ X) (Classical.propDecidable _) (w x) 0 := rfl

/-- Underlying `BDModel` of `ClassicalBDProbModel.ofFinWeight`. -/
@[simp, grind =] lemma ofFinWeight_toBDModel [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    (ofFinWeight M w hw_nonneg hw_sum).toBDModel = M := rfl

/-- Positive variable valuation of `ClassicalBDProbModel.ofFinWeight`. -/
@[simp, grind =] lemma ofFinWeight_valPos [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (p : V) :
    (ofFinWeight M w hw_nonneg hw_sum).valPos p = M.valPos p := rfl

/-- Negative variable valuation of `ClassicalBDProbModel.ofFinWeight`. -/
@[simp, grind =] lemma ofFinWeight_valNeg [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (p : V) :
    (ofFinWeight M w hw_nonneg hw_sum).valNeg p = M.valNeg p := rfl

/-- Probability of a subset $X$ in `ClassicalBDProbModel.ofFinWeight` as a filtered sum. -/
theorem ofFinWeight_prob [Fintype W] (M : BDModel V W) (w : W → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) (X : Set W)
    [DecidablePred (· ∈ X)] :
    (ofFinWeight M w hw_nonneg hw_sum).prob X = ∑ x ∈ Finset.univ.filter (· ∈ X), w x := by
  dsimp only [ofFinWeight]; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ X <;> simp [hx]

end ClassicalBDProbModel

end Papers.arxiv_2303_04565
