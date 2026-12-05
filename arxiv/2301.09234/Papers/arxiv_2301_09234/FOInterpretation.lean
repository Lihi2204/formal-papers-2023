module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import CslibFrontier.Logics.FirstOrder.Interpretation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Two-Dimensional First-Order Interpretations on Words

This module formalizes Section 4 (Definition `def:fo-interp`, Footnote 4, and the two-sorted
discipline of Theorem `thm:polyblind-refutation`) and Definition `def:d-complete` of Section 5.1
from Kiefer–Nguyên–Pradic (`arXiv:2301.09234`), built directly over `Cslib.Logic.WordMSO`'s
`wordLanguage` / `wordStructure` and bridged to `Cslib.Logic.FO.Interpretation`.

## Main definitions

* `Papers.arxiv_2301_09234.wfEval`, `wfSat`: realization of first-order word formulas on `List Γ`.
* `Papers.arxiv_2301_09234.HasTwoSorted`: syntactic two-sortedness of word formulas (`main.tex`
  Section 4, Theorem `thm:polyblind-refutation`).
* `Papers.arxiv_2301_09234.TwoDimFOInterp`: two-dimensional first-order interpretation
  `I = (I_c, I_≤)` from `Γ*` to `Ω*` (Definition `def:fo-interp`).
* `Papers.arxiv_2301_09234.TwoDimFOInterp.Represents`, `eval`, `IsTwoSorted`,
  `toFOInterpretation`: output-word semantics, total evaluation, two-sortedness, and bridge to
  `Cslib.Logic.FO.Interpretation`.
* `Papers.arxiv_2301_09234.IsDeltaComplete`, `IsDComplete`: `δ`-completeness and `d`-completeness
  for string languages (Definition `def:d-complete`).

## Main results

* `Papers.arxiv_2301_09234.TwoDimFOInterp.represents_unique`: uniqueness of the output word.
* `Papers.arxiv_2301_09234.TwoDimFOInterp.exists_represents_iff`: characterization of valid
  inputs via unique lettering and linear ordering on the domain.
* `Papers.arxiv_2301_09234.TwoDimFOInterp.eval_length_le_sq`: quadratic growth `|I(u)| ≤ |u|^2`.
* `Papers.arxiv_2301_09234.TwoDimFOInterp.isFODefinable_validDomain`: Footnote 4 of
  Definition `def:fo-interp` (the valid-input language is FO-definable).
* `Papers.arxiv_2301_09234.TwoDimFOInterp.represents_iff_foModel_equiv`: exact correspondence
  with `Cslib.Logic.FO.Interpretation.Model`.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Word-formula helpers and semantics -/

/-- Evaluation of a bounded formula over `wordLanguage Γ` in `wordStructure w`. -/
def wfEval {Γ α : Type*} {n : ℕ} (w : List Γ) (φ : (wordLanguage Γ).BoundedFormula α n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) : Prop :=
  @BoundedFormula.Realize _ _ (wordStructure w) _ _ φ v xs

/-- Evaluation of a `Formula` (zero bound variables) over `wordLanguage Γ` in `wordStructure w`. -/
def wfSat {Γ α : Type*} (w : List Γ) (φ : (wordLanguage Γ).Formula α)
    (v : α → Fin w.length) : Prop :=
  @Formula.Realize _ _ (wordStructure w) _ φ v

/-- A free variable as a term in `(wordLanguage Γ).Term (α ⊕ Fin n)`. -/
def wfVar {Γ α : Type*} {n : ℕ} (x : α) : (wordLanguage Γ).Term (α ⊕ Fin n) :=
  Term.var (Sum.inl x)

/-- A bound variable as a term in `(wordLanguage Γ).Term (α ⊕ Fin n)`. -/
def wfBVar {Γ α : Type*} {n : ℕ} (i : Fin n) : (wordLanguage Γ).Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Lift a term across one new bound variable (at `Fin.last n`). -/
def wfLiftB {Γ α : Type*} {n : ℕ} (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- Equality atom `t₁ = t₂`. -/
def wfEq {Γ α : Type*} {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  t₁.bdEqual t₂

/-- Strict order atom `t₁ < t₂`. -/
def wfLt {Γ α : Type*} {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  wordLanguage.ltSymb.boundedFormula₂ t₁ t₂

/-- Non-strict order formula `t₁ ≤ t₂`, defined as `t₁ < t₂ ∨ t₁ = t₂`. -/
def wfLe {Γ α : Type*} {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  wfLt t₁ t₂ ⊔ wfEq t₁ t₂

/-- Letter predicate atom `a(t)`. -/
def wfLetter {Γ α : Type*} {n : ℕ} (a : Γ) (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  (wordLanguage.letterSymb a).boundedFormula₁ t

/-- Maximality formula `max(t) := ∀ y, y ≤ t`. -/
def wfMax {Γ α : Type*} {n : ℕ} (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  ∀' (wfLe (wfBVar (Fin.last n)) (wfLiftB t))

/-- Immediate-predecessor formula `pred(t₁, t₂) := t₁ < t₂ ∧ ∀ z, t₁ < z → ¬(z < t₂)`. -/
def wfPred {Γ α : Type*} {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  wfLt t₁ t₂ ⊓ ∀' (wfLt (wfLiftB t₁) (wfBVar (Fin.last n)) ⟹
    ∼ (wfLt (wfBVar (Fin.last n)) (wfLiftB t₂)))

/-- Lexicographic non-strict order `(x₁, x₂) ≤_lex (y₁, y₂)`. -/
def wfLex2 {Γ α : Type*} {n : ℕ} (x₁ x₂ y₁ y₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  wfLt x₁ y₁ ⊔ (wfEq x₁ y₁ ⊓ wfLe x₂ y₂)

/-- Lexicographic non-strict order `(x₁, x₂, x₃) ≤_lex (y₁, y₂, y₃)`. -/
def wfLex3 {Γ α : Type*} {n : ℕ} (x₁ x₂ x₃ y₁ y₂ y₃ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ).BoundedFormula α n :=
  wfLt x₁ y₁ ⊔ (wfEq x₁ y₁ ⊓ wfLex2 x₂ x₃ y₂ y₃)

/-- Disjunction of a finite list of bounded formulas. -/
def wfDisj {Γ α : Type*} {n : ℕ} :
    List ((wordLanguage Γ).BoundedFormula α n) → (wordLanguage Γ).BoundedFormula α n
  | [] => ⊥
  | φ :: rest => φ ⊔ wfDisj rest

/-- Disjunction of a finitely indexed family of bounded formulas. -/
noncomputable def wfFinDisj {Γ α ι : Type*} {n : ℕ} [Fintype ι]
    (f : ι → (wordLanguage Γ).BoundedFormula α n) : (wordLanguage Γ).BoundedFormula α n :=
  wfDisj ((Finset.univ : Finset ι).toList.map f)

theorem wfSat_iff_wfEval {Γ α : Type*} (w : List Γ) (φ : (wordLanguage Γ).Formula α)
    (v : α → Fin w.length) :
    wfSat w φ v ↔ wfEval w φ v Fin.elim0 :=
  Iff.rfl

@[simp]
theorem wfEval_falsum {Γ α : Type*} {n : ℕ} (w : List Γ) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (BoundedFormula.falsum : (wordLanguage Γ).BoundedFormula α n) v xs ↔ False :=
  Iff.rfl

@[simp]
theorem wfEval_bot {Γ α : Type*} {n : ℕ} (w : List Γ) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) : wfEval w (⊥ : (wordLanguage Γ).BoundedFormula α n) v xs ↔ False :=
  Iff.rfl

@[simp]
theorem wfEval_top {Γ α : Type*} {n : ℕ} (w : List Γ) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) : wfEval w (⊤ : (wordLanguage Γ).BoundedFormula α n) v xs ↔ True :=
  by simp [wfEval]

@[simp]
theorem wfEval_not {Γ α : Type*} {n : ℕ} (w : List Γ) (φ : (wordLanguage Γ).BoundedFormula α n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (∼ φ) v xs ↔ ¬ wfEval w φ v xs := by
  let _ := wordStructure w; exact BoundedFormula.realize_not

@[simp]
theorem wfEval_imp {Γ α : Type*} {n : ℕ} (w : List Γ)
    (φ ψ : (wordLanguage Γ).BoundedFormula α n) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (φ ⟹ ψ) v xs ↔ (wfEval w φ v xs → wfEval w ψ v xs) :=
  Iff.rfl

@[simp]
theorem wfEval_inf {Γ α : Type*} {n : ℕ} (w : List Γ)
    (φ ψ : (wordLanguage Γ).BoundedFormula α n) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (φ ⊓ ψ) v xs ↔ wfEval w φ v xs ∧ wfEval w ψ v xs := by
  let _ := wordStructure w; exact BoundedFormula.realize_inf

@[simp]
theorem wfEval_sup {Γ α : Type*} {n : ℕ} (w : List Γ)
    (φ ψ : (wordLanguage Γ).BoundedFormula α n) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (φ ⊔ ψ) v xs ↔ wfEval w φ v xs ∨ wfEval w ψ v xs := by
  let _ := wordStructure w; exact BoundedFormula.realize_sup

@[simp]
theorem wfEval_all {Γ α : Type*} {n : ℕ} (w : List Γ)
    (φ : (wordLanguage Γ).BoundedFormula α (n + 1)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (∀' φ) v xs ↔ ∀ a : Fin w.length, wfEval w φ v (Fin.snoc xs a) :=
  Iff.rfl

@[simp]
theorem wfEval_ex {Γ α : Type*} {n : ℕ} (w : List Γ)
    (φ : (wordLanguage Γ).BoundedFormula α (n + 1)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (∃' φ) v xs ↔ ∃ a : Fin w.length, wfEval w φ v (Fin.snoc xs a) := by
  let _ := wordStructure w; exact BoundedFormula.realize_ex

/-- Evaluation of a term in `wordStructure w`. -/
def wfTermEval {Γ α : Type*} {n : ℕ} (w : List Γ) (t : (wordLanguage Γ).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) : Fin w.length :=
  @Term.realize _ _ (wordStructure w) _ (Sum.elim v xs) t

@[simp]
theorem wfTermEval_var_inl {Γ α : Type*} {n : ℕ} (w : List Γ) (x : α)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval w (Term.var (Sum.inl x)) v xs = v x := by rfl

@[simp]
theorem wfTermEval_var_inr {Γ α : Type*} {n : ℕ} (w : List Γ) (i : Fin n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval w (Term.var (Sum.inr i)) v xs = xs i := by rfl

@[simp]
theorem wfTermEval_wfVar {Γ α : Type*} {n : ℕ} (w : List Γ) (x : α)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval w (wfVar x) v xs = v x := by rfl

@[simp]
theorem wfTermEval_wfBVar {Γ α : Type*} {n : ℕ} (w : List Γ) (i : Fin n)
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval w (wfBVar i) v xs = xs i := by rfl

@[simp]
theorem termVar_wfVar {Γ α : Type*} {n : ℕ} (x : α) :
    termVar (wfVar (Γ := Γ) (n := n) x) = Sum.inl x := by rfl

@[simp]
theorem termVar_wfBVar {Γ α : Type*} {n : ℕ} (i : Fin n) :
    termVar (wfBVar (Γ := Γ) (α := α) i) = Sum.inr i := by rfl

@[simp]
theorem termVar_wfLiftB {Γ α : Type*} {n : ℕ} (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    termVar (wfLiftB t) = Sum.map id Fin.castSucc (termVar t) := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

@[simp]
theorem wfEval_equal {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (BoundedFormula.equal t₁ t₂) v xs ↔ wfTermEval w t₁ v xs = wfTermEval w t₂ v xs :=
  Iff.rfl

@[simp]
theorem wfEval_rel_lt {Γ α : Type*} {n : ℕ} (w : List Γ)
    (ts : Fin 2 → (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (BoundedFormula.rel wordLanguage.ltSymb ts) v xs ↔
      wfTermEval w (ts 0) v xs < wfTermEval w (ts 1) v xs := by
  unfold wfEval
  dsimp only [BoundedFormula.Realize]
  rw [wordStructure.relMap_ltSymb]
  rfl

@[simp]
theorem wfEval_rel_letter {Γ α : Type*} {n : ℕ} (w : List Γ) (a : Γ)
    (ts : Fin 1 → (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (BoundedFormula.rel (wordLanguage.letterSymb a) ts) v xs ↔
      w[wfTermEval w (ts 0) v xs] = a := by
  unfold wfEval
  dsimp only [BoundedFormula.Realize]
  rw [wordStructure.relMap_letterSymb]
  rfl

@[simp]
theorem wfTermEval_wfLiftB {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length)
    (a : Fin w.length) :
    wfTermEval w (wfLiftB t) v (Fin.snoc xs a) = wfTermEval w t v xs := by
  cases t with
  | var x =>
    cases x with
    | inl _ => rfl
    | inr i => simp [wfTermEval, wfLiftB]
  | func f _ => exact Empty.elim f

@[simp]
theorem wfEval_wfEq {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfEq t₁ t₂) v xs ↔ wfTermEval w t₁ v xs = wfTermEval w t₂ v xs :=
  Iff.rfl

@[simp]
theorem wfEval_wfLt {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfLt t₁ t₂) v xs ↔ wfTermEval w t₁ v xs < wfTermEval w t₂ v xs := by
  let _ := wordStructure w
  simp [wfEval, wfLt, wfTermEval, BoundedFormula.realize_rel₂]

@[simp]
theorem wfEval_wfLe {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfLe t₁ t₂) v xs ↔ wfTermEval w t₁ v xs ≤ wfTermEval w t₂ v xs := by
  simp only [wfLe, wfEval_sup, wfEval_wfLt, wfEval_wfEq, le_iff_lt_or_eq]

@[simp]
theorem wfEval_wfLetter {Γ α : Type*} {n : ℕ} (w : List Γ) (a : Γ)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfLetter a t) v xs ↔ w[wfTermEval w t v xs] = a := by
  let _ := wordStructure w
  simp [wfEval, wfLetter, wfTermEval, BoundedFormula.realize_rel₁]

@[simp]
theorem wfEval_wfMax {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfMax t) v xs ↔ ∀ y : Fin w.length, y ≤ wfTermEval w t v xs := by
  simp [wfMax]

@[simp]
theorem wfEval_wfPred {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfPred t₁ t₂) v xs ↔
      (wfTermEval w t₁ v xs).1 + 1 = (wfTermEval w t₂ v xs).1 := by
  simp only [wfPred, wfEval_inf, wfEval_wfLt, wfEval_all, wfEval_imp, wfEval_not,
    wfTermEval_wfLiftB, wfTermEval_wfBVar, Fin.snoc_last]
  set p := wfTermEval w t₁ v xs
  set q := wfTermEval w t₂ v xs
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt' : p.1 + 1 < q.1 := by
      have : p.1 < q.1 := hlt; omega
    exact hno ⟨p.1 + 1, by omega⟩ (by exact Nat.lt_succ_self p.1) hlt'
  · intro heq
    refine ⟨by exact Fin.lt_def.2 (by omega), fun z h1 h2 => ?_⟩
    have h1' : p.1 < z.1 := h1
    have h2' : z.1 < q.1 := h2
    omega

@[simp]
theorem wfEval_wfLex2 {Γ α : Type*} {n : ℕ} (w : List Γ)
    (x₁ x₂ y₁ y₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (wfLex2 x₁ x₂ y₁ y₂) v xs ↔
      wfTermEval w x₁ v xs < wfTermEval w y₁ v xs ∨
        (wfTermEval w x₁ v xs = wfTermEval w y₁ v xs ∧
          wfTermEval w x₂ v xs ≤ wfTermEval w y₂ v xs) := by
  simp [wfLex2]

@[simp]
theorem wfEval_wfLex3 {Γ α : Type*} {n : ℕ} (w : List Γ)
    (x₁ x₂ x₃ y₁ y₂ y₃ : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (wfLex3 x₁ x₂ x₃ y₁ y₂ y₃) v xs ↔
      wfTermEval w x₁ v xs < wfTermEval w y₁ v xs ∨
        (wfTermEval w x₁ v xs = wfTermEval w y₁ v xs ∧
          (wfTermEval w x₂ v xs < wfTermEval w y₂ v xs ∨
            (wfTermEval w x₂ v xs = wfTermEval w y₂ v xs ∧
              wfTermEval w x₃ v xs ≤ wfTermEval w y₃ v xs))) := by
  simp [wfLex3]

@[simp]
theorem wfEval_wfDisj {Γ α : Type*} {n : ℕ} (w : List Γ)
    (fs : List ((wordLanguage Γ).BoundedFormula α n)) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (wfDisj fs) v xs ↔ ∃ φ ∈ fs, wfEval w φ v xs := by
  induction fs with
  | nil => simp [wfDisj]
  | cons φ rest ih => simp [wfDisj, ih]

@[simp]
theorem wfEval_wfFinDisj {Γ α ι : Type*} {n : ℕ} [Fintype ι] (w : List Γ)
    (f : ι → (wordLanguage Γ).BoundedFormula α n) (v : α → Fin w.length)
    (xs : Fin n → Fin w.length) :
    wfEval w (wfFinDisj f) v xs ↔ ∃ i : ι, wfEval w (f i) v xs := by
  simp [wfFinDisj]

theorem wfSat_relabel {Γ α β : Type*} (w : List Γ) (g : α → β)
    (φ : (wordLanguage Γ).Formula α) (v : β → Fin w.length) :
    wfSat w (φ.relabel g) v ↔ wfSat w φ (v ∘ g) := by
  let _ := wordStructure w
  exact Formula.realize_relabel

/-! ## Syntactic two-sorted discipline (Theorem `thm:polyblind-refutation`) -/

/-- A word formula `φ` is syntactically two-sorted under sort assignment `s : α ⊕ Fin n → Fin 2`
if variables of different sorts are never compared by equality or `<`, and every bound quantifier
assigns a single sort in `Fin 2` to its bound variable (`main.tex` Section 4, proof of
Theorem `thm:polyblind-refutation`). -/
inductive HasTwoSorted {Γ α : Type*} :
    ∀ {n : ℕ}, (α ⊕ Fin n → Fin 2) → (wordLanguage Γ).BoundedFormula α n → Prop
  | falsum {n : ℕ} {s : α ⊕ Fin n → Fin 2} : HasTwoSorted s ⊥
  | equal {n : ℕ} {s : α ⊕ Fin n → Fin 2}
      (t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)) :
      s (termVar t₁) = s (termVar t₂) → HasTwoSorted s (t₁.bdEqual t₂)
  | rel_lt {n : ℕ} {s : α ⊕ Fin n → Fin 2}
      (ts : Fin 2 → (wordLanguage Γ).Term (α ⊕ Fin n)) :
      s (termVar (ts 0)) = s (termVar (ts 1)) →
      HasTwoSorted s (BoundedFormula.rel wordLanguage.ltSymb ts)
  | rel_letter {n : ℕ} {s : α ⊕ Fin n → Fin 2} (a : Γ)
      (ts : Fin 1 → (wordLanguage Γ).Term (α ⊕ Fin n)) :
      HasTwoSorted s (BoundedFormula.rel (wordLanguage.letterSymb a) ts)
  | imp {n : ℕ} {s : α ⊕ Fin n → Fin 2}
      {φ ψ : (wordLanguage Γ).BoundedFormula α n} :
      HasTwoSorted s φ → HasTwoSorted s ψ → HasTwoSorted s (φ ⟹ ψ)
  | all {n : ℕ} {s : α ⊕ Fin n → Fin 2}
      {φ : (wordLanguage Γ).BoundedFormula α (n + 1)} (c : Fin 2) :
      HasTwoSorted (Sum.elim (s ∘ Sum.inl) (Fin.snoc (s ∘ Sum.inr) c)) φ →
      HasTwoSorted s (∀' φ)

theorem HasTwoSorted.congr {Γ α : Type*} {n : ℕ} {s₁ s₂ : α ⊕ Fin n → Fin 2}
    {φ : (wordLanguage Γ).BoundedFormula α n} (h : HasTwoSorted s₁ φ) (heq : s₁ = s₂) :
    HasTwoSorted s₂ φ := heq ▸ h

theorem HasTwoSorted.not {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {φ : (wordLanguage Γ).BoundedFormula α n} (h : HasTwoSorted s φ) :
    HasTwoSorted s (∼ φ) := .imp h .falsum

theorem HasTwoSorted.top {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2} :
    HasTwoSorted s (⊤ : (wordLanguage Γ).BoundedFormula α n) := .not .falsum

theorem HasTwoSorted.inf {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {φ ψ : (wordLanguage Γ).BoundedFormula α n} (hφ : HasTwoSorted s φ) (hψ : HasTwoSorted s ψ) :
    HasTwoSorted s (φ ⊓ ψ) := .not (.imp hφ (.not hψ))

theorem HasTwoSorted.sup {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {φ ψ : (wordLanguage Γ).BoundedFormula α n} (hφ : HasTwoSorted s φ) (hψ : HasTwoSorted s ψ) :
    HasTwoSorted s (φ ⊔ ψ) := .imp (.not hφ) hψ

theorem HasTwoSorted.ex {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {φ : (wordLanguage Γ).BoundedFormula α (n + 1)} (c : Fin 2)
    (h : HasTwoSorted (Sum.elim (s ∘ Sum.inl) (Fin.snoc (s ∘ Sum.inr) c)) φ) :
    HasTwoSorted s (∃' φ) := .not (.all c (.not h))

theorem HasTwoSorted.wfEq {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)} (h : s (termVar t₁) = s (termVar t₂)) :
    HasTwoSorted s (wfEq t₁ t₂) := .equal t₁ t₂ h

theorem HasTwoSorted.wfLt {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)} (h : s (termVar t₁) = s (termVar t₂)) :
    HasTwoSorted s (wfLt t₁ t₂) := .rel_lt ![t₁, t₂] h

theorem HasTwoSorted.wfLe {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)} (h : s (termVar t₁) = s (termVar t₂)) :
    HasTwoSorted s (wfLe t₁ t₂) := .sup (.wfLt h) (.wfEq h)

theorem HasTwoSorted.wfLetter {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    (a : Γ) (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    HasTwoSorted s (wfLetter a t) := .rel_letter a ![t]

theorem HasTwoSorted.wfMax {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    HasTwoSorted s (wfMax t) := by
  refine .all (s (termVar t)) (.wfLe ?_)
  rw [termVar_wfLiftB]
  cases termVar t with
  | inl a => simp
  | inr i => simp

theorem HasTwoSorted.wfPred {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {t₁ t₂ : (wordLanguage Γ).Term (α ⊕ Fin n)} (h : s (termVar t₁) = s (termVar t₂)) :
    HasTwoSorted s (wfPred t₁ t₂) := by
  refine .inf (.wfLt h) (.all (s (termVar t₁)) (.imp (.wfLt ?_) (.not (.wfLt ?_))))
  · rw [termVar_wfLiftB]
    cases termVar t₁ with
    | inl a => simp [wfBVar]
    | inr i => simp [wfBVar]
  · rw [termVar_wfLiftB, h]
    cases termVar t₂ with
    | inl a => simp [wfBVar]
    | inr i => simp [wfBVar]

theorem HasTwoSorted.wfLex2 {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {x₁ x₂ y₁ y₂ : (wordLanguage Γ).Term (α ⊕ Fin n)}
    (h₁ : s (termVar x₁) = s (termVar y₁))
    (h₂ : s (termVar x₂) = s (termVar y₂)) :
    HasTwoSorted s (wfLex2 x₁ x₂ y₁ y₂) :=
  .sup (.wfLt h₁) (.inf (.wfEq h₁) (.wfLe h₂))

theorem HasTwoSorted.wfLex3 {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {x₁ x₂ x₃ y₁ y₂ y₃ : (wordLanguage Γ).Term (α ⊕ Fin n)}
    (h₁ : s (termVar x₁) = s (termVar y₁))
    (h₂ : s (termVar x₂) = s (termVar y₂))
    (h₃ : s (termVar x₃) = s (termVar y₃)) :
    HasTwoSorted s (wfLex3 x₁ x₂ x₃ y₁ y₂ y₃) :=
  .sup (.wfLt h₁) (.inf (.wfEq h₁) (.wfLex2 h₂ h₃))

theorem HasTwoSorted.wfDisj {Γ α : Type*} {n : ℕ} {s : α ⊕ Fin n → Fin 2}
    {fs : List ((wordLanguage Γ).BoundedFormula α n)}
    (h : ∀ φ ∈ fs, HasTwoSorted s φ) : HasTwoSorted s (wfDisj fs) := by
  induction fs with
  | nil => exact .falsum
  | cons φ rest ih =>
    exact .sup (h φ (List.mem_cons_self ..)) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

theorem HasTwoSorted.wfFinDisj {Γ α ι : Type*} {n : ℕ} [Fintype ι] {s : α ⊕ Fin n → Fin 2}
    {f : ι → (wordLanguage Γ).BoundedFormula α n} (h : ∀ i, HasTwoSorted s (f i)) :
    HasTwoSorted s (wfFinDisj f) :=
  .wfDisj fun φ hφ => by
    rcases List.mem_map.1 hφ with ⟨i, _, rfl⟩
    exact h i

theorem HasTwoSorted.relabel {Γ α β : Type*} {s : α ⊕ Fin 0 → Fin 2}
    {s' : β ⊕ Fin 0 → Fin 2} (g : α → β)
    {φ : (wordLanguage Γ).Formula α} (h : HasTwoSorted s φ)
    (hs : ∀ a, s' (Sum.inl (g a)) = s (Sum.inl a)) :
    HasTwoSorted s' (φ.relabel g) := by
  have aux : ∀ {n : ℕ} {s : α ⊕ Fin n → Fin 2} {s' : β ⊕ Fin (0 + n) → Fin 2}
      {φ : (wordLanguage Γ).BoundedFormula α n},
      HasTwoSorted s φ →
      (∀ a, s' (Sum.inl (g a)) = s (Sum.inl a)) →
      (∀ i : Fin n, s' (Sum.inr (Fin.natAdd 0 i)) = s (Sum.inr i)) →
      HasTwoSorted s' (φ.relabel (Sum.inl ∘ g : α → β ⊕ Fin 0)) := by
    intro n s s' φ h hga hgi
    induction h with
    | @falsum n s => exact .falsum
    | @equal n s t₁ t₂ heq =>
      refine .equal _ _ ?_
      have ht : ∀ t : (wordLanguage Γ).Term (α ⊕ Fin n),
          s' (termVar (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ g) n))) =
            s (termVar t) := by
        intro t
        cases t with
        | func f _ => exact Empty.elim f
        | var x =>
          cases x with
          | inl a => exact hga a
          | inr i => exact hgi i
      change s' (termVar (t₁.relabel _)) = s' (termVar (t₂.relabel _))
      rw [ht, ht, heq]
    | @rel_lt n s ts heq =>
      refine .rel_lt _ ?_
      have ht : ∀ t : (wordLanguage Γ).Term (α ⊕ Fin n),
          s' (termVar (t.relabel (BoundedFormula.relabelAux (Sum.inl ∘ g) n))) =
            s (termVar t) := by
        intro t
        cases t with
        | func f _ => exact Empty.elim f
        | var x =>
          cases x with
          | inl a => exact hga a
          | inr i => exact hgi i
      change s' (termVar ((ts 0).relabel _)) = s' (termVar ((ts 1).relabel _))
      rw [ht, ht, heq]
    | rel_letter a ts => exact .rel_letter a _
    | imp _ _ ih1 ih2 => exact .imp (ih1 hga hgi) (ih2 hga hgi)
    | all c _ ih =>
      rw [BoundedFormula.relabel_all]
      refine .all c (ih hga fun i => ?_)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.natAdd_last]
      · simpa [Fin.natAdd_castSucc] using hgi j
  exact aux h hs (fun i => i.elim0)

/-- Embed a `Formula` with free variables `α` into `BoundedFormula β n` by substituting each free
variable `a : α` with a term `t a` in `β ⊕ Fin n`. -/
def wfSubstFormula {Γ α β : Type*} {n : ℕ} (t : α → (wordLanguage Γ).Term (β ⊕ Fin n)) :
    ∀ {m : ℕ}, (wordLanguage Γ).BoundedFormula α m → (wordLanguage Γ).BoundedFormula β (n + m)
  | _, .falsum => ⊥
  | m, .equal u₁ u₂ =>
    let liftTerm : (wordLanguage Γ).Term (α ⊕ Fin m) → (wordLanguage Γ).Term (β ⊕ Fin (n + m))
      | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
      | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
      | .func f _ => Empty.elim f
    (liftTerm u₁).bdEqual (liftTerm u₂)
  | m, .rel R ts =>
    let liftTerm : (wordLanguage Γ).Term (α ⊕ Fin m) → (wordLanguage Γ).Term (β ⊕ Fin (n + m))
      | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
      | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
      | .func f _ => Empty.elim f
    BoundedFormula.rel R (fun i => liftTerm (ts i))
  | _, .imp φ ψ => (wfSubstFormula t φ) ⟹ (wfSubstFormula t ψ)
  | _, .all φ => ∀' (wfSubstFormula t φ)

private theorem wfSubstFormula_aux {Γ α β : Type*} {n : ℕ} (w : List Γ)
    (t : α → (wordLanguage Γ).Term (β ⊕ Fin n)) (v : β → Fin w.length)
    (xs : Fin n → Fin w.length) :
    ∀ {m : ℕ} (φ : (wordLanguage Γ).BoundedFormula α m) (ys : Fin m → Fin w.length),
      wfEval w (wfSubstFormula t φ) v (Fin.append xs ys) ↔
        wfEval w φ (fun a => wfTermEval w (t a) v xs) ys
  | _, .falsum, _ => Iff.rfl
  | m, .equal u₁ u₂, ys => by
    have ht : ∀ u : (wordLanguage Γ).Term (α ⊕ Fin m),
        wfTermEval w
          (match u with
            | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
            | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
            | .func f _ => Empty.elim f) v (Fin.append xs ys) =
          wfTermEval w u (fun a => wfTermEval w (t a) v xs) ys := by
      intro u
      cases u with
      | func f _ => exact Empty.elim f
      | var x =>
        cases x with
        | inr j => simp [wfTermEval]
        | inl a =>
          cases hta : t a with
          | func f _ => exact Empty.elim f
          | var y =>
            cases y with
            | inl b => simp [wfTermEval, hta]
            | inr i => simp [wfTermEval, hta]
    change wfTermEval w _ v (Fin.append xs ys) = wfTermEval w _ v (Fin.append xs ys) ↔
      wfTermEval w u₁ _ ys = wfTermEval w u₂ _ ys
    rw [ht u₁, ht u₂]
  | m, .rel R ts, ys => by
    have ht : ∀ u : (wordLanguage Γ).Term (α ⊕ Fin m),
        wfTermEval w
          (match u with
            | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
            | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
            | .func f _ => Empty.elim f) v (Fin.append xs ys) =
          wfTermEval w u (fun a => wfTermEval w (t a) v xs) ys := by
      intro u
      cases u with
      | func f _ => exact Empty.elim f
      | var x =>
        cases x with
        | inr j => simp [wfTermEval]
        | inl a =>
          cases hta : t a with
          | func f _ => exact Empty.elim f
          | var y =>
            cases y with
            | inl b => simp [wfTermEval, hta]
            | inr i => simp [wfTermEval, hta]
    cases R with
    | lt =>
      have hrel : ∀ f : Fin 2 → Fin w.length,
          @Structure.RelMap _ _ (wordStructure w) 2 wordLanguage.ltSymb f ↔ f 0 < f 1 :=
        fun f => wordStructure.relMap_ltSymb w f
      unfold wfEval wfSubstFormula
      dsimp only [BoundedFormula.Realize]
      change @Structure.RelMap _ _ (wordStructure w) 2 wordLanguage.ltSymb _ ↔
        @Structure.RelMap _ _ (wordStructure w) 2 wordLanguage.ltSymb _
      rw [hrel, hrel]
      exact (congrArg₂ (· < ·) (ht (ts 0)) (ht (ts 1))).to_iff
    | letter a =>
      have hrel : ∀ f : Fin 1 → Fin w.length,
          @Structure.RelMap _ _ (wordStructure w) 1 (wordLanguage.letterSymb a) f ↔ w[f 0] = a :=
        fun f => wordStructure.relMap_letterSymb w a f
      unfold wfEval wfSubstFormula
      dsimp only [BoundedFormula.Realize]
      change @Structure.RelMap _ _ (wordStructure w) 1 (wordLanguage.letterSymb a) _ ↔
        @Structure.RelMap _ _ (wordStructure w) 1 (wordLanguage.letterSymb a) _
      rw [hrel, hrel]
      exact (congrArg (fun x => w[x] = a) (ht (ts 0))).to_iff
  | _, .imp φ ψ, ys => by
    simp only [wfSubstFormula, wfEval_imp, wfSubstFormula_aux w t v xs φ ys,
      wfSubstFormula_aux w t v xs ψ ys]
  | m, .all φ, ys => by
    simp only [wfSubstFormula, wfEval_all]
    refine forall_congr' fun a => ?_
    have happ : Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [Fin.snoc_last]
        have hl : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
        rw [hl, Fin.append_right, Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [Fin.castSucc_castAdd]
        · simp [Fin.castSucc_natAdd]
    rw [happ, wfSubstFormula_aux w t v xs φ (Fin.snoc ys a)]

@[simp]
theorem wfEval_wfSubstFormula {Γ α β : Type*} {n : ℕ} (w : List Γ)
    (t : α → (wordLanguage Γ).Term (β ⊕ Fin n)) (φ : (wordLanguage Γ).Formula α)
    (v : β → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfSubstFormula t φ) v xs ↔
      wfSat w φ (fun a => wfTermEval w (t a) v xs) := by
  have h := wfSubstFormula_aux w t v xs φ Fin.elim0
  have happ : Fin.append xs (Fin.elim0 : Fin 0 → Fin w.length) = xs := by
    funext i; exact Fin.append_left xs Fin.elim0 i
  rwa [happ] at h

private theorem hasTwoSorted_wfSubstFormula_aux {Γ α β : Type*} {n : ℕ}
    (t : α → (wordLanguage Γ).Term (β ⊕ Fin n)) (sβ : β ⊕ Fin n → Fin 2) :
    ∀ {m : ℕ} {sα : α ⊕ Fin m → Fin 2} {φ : (wordLanguage Γ).BoundedFormula α m},
      HasTwoSorted sα φ →
      (∀ a, sβ (termVar (t a)) = sα (Sum.inl a)) →
      HasTwoSorted
        (Sum.elim (sβ ∘ Sum.inl) (Fin.append (sβ ∘ Sum.inr) (sα ∘ Sum.inr)))
        (wfSubstFormula t φ)
  | _, _, _, .falsum, _ => .falsum
  | m, sα, _, .equal u₁ u₂ heq, ht => by
    have hvar : ∀ u : (wordLanguage Γ).Term (α ⊕ Fin m),
        Sum.elim (sβ ∘ Sum.inl) (Fin.append (sβ ∘ Sum.inr) (sα ∘ Sum.inr))
          (termVar (match u with
            | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
            | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
            | .func f _ => Empty.elim f)) = sα (termVar u) := by
      intro u
      cases u with
      | func f _ => exact Empty.elim f
      | var x =>
        cases x with
        | inr j => simp
        | inl a =>
          have hta := ht a
          dsimp only
          cases htu : t a with
          | func f _ => exact Empty.elim f
          | var y =>
            rw [htu] at hta
            cases y with
            | inl b => simpa using hta
            | inr i => simpa using hta
    exact .equal _ _ (by rw [hvar u₁, hvar u₂, heq])
  | m, sα, _, .rel_lt ts heq, ht => by
    have hvar : ∀ u : (wordLanguage Γ).Term (α ⊕ Fin m),
        Sum.elim (sβ ∘ Sum.inl) (Fin.append (sβ ∘ Sum.inr) (sα ∘ Sum.inr))
          (termVar (match u with
            | .var (.inl a) => (t a).relabel (Sum.map id (Fin.castAdd m))
            | .var (.inr j) => Term.var (Sum.inr (Fin.natAdd n j))
            | .func f _ => Empty.elim f)) = sα (termVar u) := by
      intro u
      cases u with
      | func f _ => exact Empty.elim f
      | var x =>
        cases x with
        | inr j => simp
        | inl a =>
          have hta := ht a
          dsimp only
          cases htu : t a with
          | func f _ => exact Empty.elim f
          | var y =>
            rw [htu] at hta
            cases y with
            | inl b => simpa using hta
            | inr i => simpa using hta
    exact .rel_lt _ (by rw [hvar (ts 0), hvar (ts 1), heq])
  | _, _, _, .rel_letter a _, _ => .rel_letter a _
  | _, _, _, .imp h₁ h₂, ht =>
    .imp (hasTwoSorted_wfSubstFormula_aux t sβ h₁ ht) (hasTwoSorted_wfSubstFormula_aux t sβ h₂ ht)
  | m, sα, _, .all c hφ, ht => by
    refine .all c ?_
    have ih := hasTwoSorted_wfSubstFormula_aux t sβ hφ (fun a => ht a)
    refine ih.congr ?_
    funext x
    cases x with
    | inl b => rfl
    | inr k =>
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have hl : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [Nat.add_eq])
        simp only [Sum.elim_inr]
        rw [hl, Fin.append_right]
        simp [Fin.snoc_last]
      · simp only [Sum.elim_inr, Fin.snoc_castSucc, Function.comp_apply]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp [Fin.castSucc_castAdd]
        · simp [Fin.castSucc_natAdd]

theorem HasTwoSorted.wfSubstFormula {Γ α β : Type*} {n : ℕ}
    (t : α → (wordLanguage Γ).Term (β ⊕ Fin n)) {sα : α ⊕ Fin 0 → Fin 2}
    {sβ : β ⊕ Fin n → Fin 2} {φ : (wordLanguage Γ).Formula α}
    (h : HasTwoSorted sα φ) (ht : ∀ a, sβ (termVar (t a)) = sα (Sum.inl a)) :
    HasTwoSorted sβ (wfSubstFormula t φ) := by
  have h1 := hasTwoSorted_wfSubstFormula_aux t sβ h ht
  refine h1.congr ?_
  funext x
  cases x with
  | inl b => rfl
  | inr i => exact Fin.append_left (sβ ∘ Sum.inr) (sα ∘ Sum.inr) i

/-! ## Two-dimensional first-order interpretations (Definition `def:fo-interp`) -/

/-- A two-dimensional first-order interpretation from `Γ*` to `Ω*` (Definition `def:fo-interp` of
Kiefer–Nguyên–Pradic, `arXiv:2301.09234`): unary formulas `letter c` for each `c : Ω` in free
variables `(x₁, x₂)` (`Fin 2`) and a binary order formula `le` in free variables
`((x₁, x₂), (y₁, y₂))` (`Fin 2 × Fin 2`). -/
structure TwoDimFOInterp (Γ Ω : Type*) where
  /-- Defining formula `I_c(x₁, x₂)` for output letter `c`. -/
  letter : Ω → (wordLanguage Γ).Formula (Fin 2)
  /-- Defining formula `I_≤(x₁, x₂, y₁, y₂)` for the output linear order `≤`. -/
  le : (wordLanguage Γ).Formula (Fin 2 × Fin 2)

namespace TwoDimFOInterp

/-- Assignment of `Fin 2` from a pair of positions `(i₁, i₂)`. -/
def pairAssign {n : ℕ} (p : Fin n × Fin n) : Fin 2 → Fin n
  | 0 => p.1
  | 1 => p.2

/-- Assignment of `Fin 2 × Fin 2` from two pairs of positions `(p, q)`. -/
def pairPairAssign {n : ℕ} (p q : Fin n × Fin n) : Fin 2 × Fin 2 → Fin n
  | (0, i) => pairAssign p i
  | (1, i) => pairAssign q i

@[simp] theorem pairAssign_zero {n : ℕ} (p : Fin n × Fin n) : pairAssign p 0 = p.1 := by rfl
@[simp] theorem pairAssign_one {n : ℕ} (p : Fin n × Fin n) : pairAssign p 1 = p.2 := by rfl
@[simp] theorem pairPairAssign_zero {n : ℕ} (p q : Fin n × Fin n) (i : Fin 2) :
    pairPairAssign p q (0, i) = pairAssign p i := by rfl
@[simp] theorem pairPairAssign_one {n : ℕ} (p q : Fin n × Fin n) (i : Fin 2) :
    pairPairAssign p q (1, i) = pairAssign q i := by rfl

/-- Unary letter predicate `u ⊨ I_c(p₁, p₂)` in the output structure `O^I_u`. -/
def relLetter {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) (c : Ω)
    (p : Fin u.length × Fin u.length) : Prop :=
  wfSat u (I.letter c) (pairAssign p)

theorem relLetter_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) (c : Ω)
    (p : Fin u.length × Fin u.length) :
    I.relLetter u c p ↔ wfSat u (I.letter c) (pairAssign p) :=
  Iff.rfl

/-- Domain `{ ⟨i₁, i₂⟩ | ∃ c : Ω, u ⊨ I_c(i₁, i₂) }` of `O^I_u`. -/
def dom {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) :
    Set (Fin u.length × Fin u.length) :=
  { p | ∃ c : Ω, I.relLetter u c p }

theorem mem_dom_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ)
    (p : Fin u.length × Fin u.length) :
    p ∈ I.dom u ↔ ∃ c : Ω, I.relLetter u c p :=
  Iff.rfl

/-- Binary order relation `u ⊨ I_≤(p₁, p₂, q₁, q₂)` in `O^I_u`. -/
def relLe {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ)
    (p q : Fin u.length × Fin u.length) : Prop :=
  wfSat u I.le (pairPairAssign p q)

theorem relLe_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ)
    (p q : Fin u.length × Fin u.length) :
    I.relLe u p q ↔ wfSat u I.le (pairPairAssign p q) :=
  Iff.rfl

/-- `I.Represents u v` holds when the interpreted structure `O^I_u` is isomorphic to the word
structure of `v` (with unary letter predicates and non-strict linear order `≤`). -/
def Represents {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) (v : List Ω) : Prop :=
  ∃ e : { p : Fin u.length × Fin u.length // p ∈ I.dom u } ≃ Fin v.length,
    (∀ p c, I.relLetter u c p.1 ↔ v[e p] = c) ∧
    (∀ p q, I.relLe u p.1 q.1 ↔ e p ≤ e q)

theorem represents_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) (v : List Ω) :
    I.Represents u v ↔
      ∃ e : { p : Fin u.length × Fin u.length // p ∈ I.dom u } ≃ Fin v.length,
        (∀ p c, I.relLetter u c p.1 ↔ v[e p] = c) ∧
        (∀ p q, I.relLe u p.1 q.1 ↔ e p ≤ e q) :=
  Iff.rfl

/-- The output word represented by `O^I_u` is unique if it exists. -/
theorem represents_unique {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ} {v₁ v₂ : List Ω}
    (h₁ : I.Represents u v₁) (h₂ : I.Represents u v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨e₁, hlet₁, hle₁⟩
  rcases h₂ with ⟨e₂, hlet₂, hle₂⟩
  let iso : Fin v₁.length ≃o Fin v₂.length :=
    { toEquiv := e₁.symm.trans e₂
      map_rel_iff' := fun {a b} => by
        change e₂ (e₁.symm a) ≤ e₂ (e₁.symm b) ↔ a ≤ b
        rw [← hle₂, hle₁, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hlen : v₁.length = v₂.length := by
    simpa using Fintype.card_congr iso.toEquiv
  have hiso : ∀ i : Fin v₁.length, (iso i).1 = i.1 := by
    have hcomp : iso.trans (Fin.castOrderIso hlen.symm) = OrderIso.refl (Fin v₁.length) :=
      Subsingleton.elim _ _
    intro i
    have hi := congrArg (fun f => (f i).1) hcomp
    simp only [OrderIso.trans_apply, OrderIso.refl_apply, Fin.castOrderIso_apply,
      Fin.val_cast] at hi
    exact hi
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  let idx₁ : Fin v₁.length := ⟨i, hi₁⟩
  have hidx₂ : e₂ (e₁.symm idx₁) = ⟨i, hi₂⟩ := Fin.ext (hiso idx₁)
  have h1 := (hlet₁ (e₁.symm idx₁) v₁[i]).2 (by simp [idx₁])
  have h2 := (hlet₂ (e₁.symm idx₁) v₁[i]).1 h1
  have h2' : v₂[i] = v₁[i] := by simpa [hidx₂] using h2
  exact h2'.symm

/-- Total string-to-string function defined by a two-dimensional FO interpretation: returns the
unique `v` with `O^I_u ≅ v`, or `[]` when no such `v` exists (Definition `def:fo-interp`). -/
noncomputable def eval {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) : List Ω := by
  classical
  exact if h : ∃ v, I.Represents u v then Classical.choose h else []

/-- Output language `Image(I) = Set.range I.eval` of a 2D FO interpretation. -/
noncomputable def image {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) : Language Ω :=
  Set.range I.eval

theorem eval_eq_of_represents {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ} {v : List Ω}
    (h : I.Represents u v) : I.eval u = v := by
  classical
  have hex : ∃ v', I.Represents u v' := ⟨v, h⟩
  simp only [eval, hex, ↓reduceDIte]
  exact I.represents_unique (Classical.choose_spec hex) h

theorem eval_eq_nil_of_not_represents {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (h : ¬ ∃ v, I.Represents u v) : I.eval u = [] := by
  classical
  simp [eval, h]

theorem represents_of_eval_ne_nil {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) {u : List Γ}
    (h : I.eval u ≠ []) : I.Represents u (I.eval u) := by
  classical
  by_cases hex : ∃ v, I.Represents u v
  · simp only [eval, hex, ↓reduceDIte]; exact Classical.choose_spec hex
  · exact absurd (I.eval_eq_nil_of_not_represents hex) h

/-- Quadratic length bound: every two-dimensional FO interpretation satisfies `|I(u)| ≤ |u|^2`. -/
theorem eval_length_le_sq {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) :
    (I.eval u).length ≤ u.length ^ 2 := by
  classical
  by_cases hex : ∃ v, I.Represents u v
  · rcases hex with ⟨v, hv⟩
    rw [I.eval_eq_of_represents hv]
    rcases hv with ⟨e, _, _⟩
    have hcard : v.length = Fintype.card { p : Fin u.length × Fin u.length // p ∈ I.dom u } := by
      simpa using (Fintype.card_congr e.symm)
    rw [hcard]
    calc Fintype.card { p : Fin u.length × Fin u.length // p ∈ I.dom u }
        ≤ Fintype.card (Fin u.length × Fin u.length) := Fintype.card_subtype_le _
      _ = u.length ^ 2 := by simp [sq]
  · rw [I.eval_eq_nil_of_not_represents hex]; simp

private structure DomBox (α : Type*) where
  val : α

/-- Semantic characterization of when `O^I_u` is isomorphic to a word structure: every domain pair
satisfies at most one letter formula, and `I_≤` is a total linear order on `I.dom u`. -/
theorem exists_represents_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (u : List Γ) :
    (∃ v, I.Represents u v) ↔
      (∀ p ∈ I.dom u, ∀ c d, I.relLetter u c p → I.relLetter u d p → c = d) ∧
      (∀ p ∈ I.dom u, I.relLe u p p) ∧
      (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q → I.relLe u q p → p = q) ∧
      (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, ∀ r ∈ I.dom u,
        I.relLe u p q → I.relLe u q r → I.relLe u p r) ∧
      (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q ∨ I.relLe u q p) := by
  classical
  constructor
  · rintro ⟨v, e, hlet, hle⟩
    refine ⟨fun p hp c d hc hd => ?_, fun p hp => ?_, fun p hp q hq h1 h2 => ?_,
      fun p hp q hq r hr h1 h2 => ?_, fun p hp q hq => ?_⟩
    · rw [← (hlet ⟨p, hp⟩ c).1 hc, ← (hlet ⟨p, hp⟩ d).1 hd]
    · exact (hle ⟨p, hp⟩ ⟨p, hp⟩).2 le_rfl
    · exact congrArg Subtype.val (e.injective (le_antisymm ((hle ⟨p, hp⟩ ⟨q, hq⟩).1 h1)
        ((hle ⟨q, hq⟩ ⟨p, hp⟩).1 h2)))
    · exact (hle ⟨p, hp⟩ ⟨r, hr⟩).2 (le_trans ((hle ⟨p, hp⟩ ⟨q, hq⟩).1 h1)
        ((hle ⟨q, hq⟩ ⟨r, hr⟩).1 h2))
    · rcases le_total (e ⟨p, hp⟩) (e ⟨q, hq⟩) with h | h
      · exact Or.inl ((hle ⟨p, hp⟩ ⟨q, hq⟩).2 h)
      · exact Or.inr ((hle ⟨q, hq⟩ ⟨p, hp⟩).2 h)
  · rintro ⟨huniq, hrefl, hantisym, htrans, htot⟩
    let D := { p : Fin u.length × Fin u.length // p ∈ I.dom u }
    let boxEquiv : D ≃ DomBox D := ⟨DomBox.mk, DomBox.val, fun _ => rfl, fun _ => rfl⟩
    let _ : Fintype (DomBox D) := Fintype.ofEquiv D boxEquiv
    let _ : LinearOrder (DomBox D) :=
      { le := fun a b => I.relLe u a.val.1 b.val.1
        lt := fun a b => I.relLe u a.val.1 b.val.1 ∧ ¬ I.relLe u b.val.1 a.val.1
        lt_iff_le_not_ge := fun _ _ => Iff.rfl
        le_refl := fun a => hrefl a.val.1 a.val.2
        le_trans := fun a b c h1 h2 =>
          htrans a.val.1 a.val.2 b.val.1 b.val.2 c.val.1 c.val.2 h1 h2
        le_antisymm := fun a b h1 h2 =>
          congrArg DomBox.mk (Subtype.ext (hantisym a.val.1 a.val.2 b.val.1 b.val.2 h1 h2))
        le_total := fun a b => htot a.val.1 a.val.2 b.val.1 b.val.2
        toDecidableLE := Classical.decRel _ }
    let e : DomBox D ≃o Fin (Fintype.card (DomBox D)) :=
      (Fintype.orderIsoFinOfCardEq (α := DomBox D) rfl).symm
    let lbl (a : D) : Ω := Classical.choose a.2
    have hlbl : ∀ a : D, I.relLetter u (lbl a) a.1 := fun a => Classical.choose_spec a.2
    let v : List Ω := List.ofFn fun i : Fin (Fintype.card (DomBox D)) => lbl (e.symm i).val
    refine ⟨v, (boxEquiv.trans e.toEquiv).trans (Fin.castOrderIso (by simp [v])).toEquiv,
      fun p c => ?_, fun p q => ?_⟩
    · simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply, boxEquiv,
        Equiv.coe_fn_mk, v]
      have hget : (List.ofFn fun i : Fin (Fintype.card (DomBox D)) => lbl (e.symm i).val)[
          (Fin.cast List.length_ofFn.symm (e ⟨p⟩)).1] = lbl p := by
        rw [List.getElem_ofFn]
        change lbl (e.symm (e ⟨p⟩)).val = lbl p
        rw [e.symm_apply_apply]
      change I.relLetter u c p.1 ↔
        (List.ofFn fun i : Fin (Fintype.card (DomBox D)) => lbl (e.symm i).val)[
          (Fin.cast List.length_ofFn.symm (e ⟨p⟩)).1] = c
      rw [hget]
      exact ⟨fun hc => huniq p.1 p.2 (lbl p) c (hlbl p) hc, fun hc => hc ▸ hlbl p⟩
    · have hle_e : e ⟨p⟩ ≤ e ⟨q⟩ ↔ I.relLe u p.1 q.1 := e.le_iff_le
      simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
        Fin.cast_le_cast, boxEquiv, Equiv.coe_fn_mk]
      exact hle_e.symm

/-- Bridge from `TwoDimFOInterp` to `Cslib.Logic.FO.Interpretation` over `wordLanguage` (where the
target strict order `<` is interpreted as `I_≤(x, y) ∧ x ≠ y`). -/
noncomputable def toFOInterpretation {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω) :
    Cslib.Logic.FO.Interpretation (wordLanguage Γ) (wordLanguage Ω) (Fin 2) where
  domain := wfFinDisj I.letter
  rel := fun {n} R =>
    match n, R with
    | _, .lt =>
      I.le ⊓ ∼ (wfEq (wfVar (0, 0)) (wfVar (1, 0)) ⊓ wfEq (wfVar (0, 1)) (wfVar (1, 1)))
    | _, .letter c => (I.letter c).relabel fun i => (0, i)

/-- Exact correspondence between `TwoDimFOInterp.Represents` (non-strict `≤`) and isomorphism of
`Cslib.Logic.FO.Interpretation.Model` (strict `<`): they coincide whenever `I_≤` is reflexive on
the interpreted domain. -/
theorem represents_iff_foModel_equiv {Γ Ω : Type*} [Fintype Ω] (I : TwoDimFOInterp Γ Ω)
    (u : List Γ) (v : List Ω) :
    I.Represents u v ↔
      (∀ p ∈ I.dom u, I.relLe u p p) ∧
      let _ := wordStructure u
      let _ := wordStructure v
      Nonempty (I.toFOInterpretation.Model (Fin u.length) ≃[wordLanguage Ω] Fin v.length) := by
  let _ := wordStructure u
  let _ := wordStructure v
  let domEquiv : { p : Fin u.length × Fin u.length // p ∈ I.dom u } ≃
      I.toFOInterpretation.Model (Fin u.length) :=
    { toFun := fun p =>
        Interpretation.Model.mk (pairAssign p.1) (by
          change wfSat u (wfFinDisj I.letter) (pairAssign p.1)
          rw [wfSat_iff_wfEval, wfEval_wfFinDisj]
          exact p.2)
      invFun := fun m =>
        ⟨(m.1 0, m.1 1), by
          have hm : wfSat u (wfFinDisj I.letter) m.1 := m.2
          rw [wfSat_iff_wfEval, wfEval_wfFinDisj] at hm
          rcases hm with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have hpa : pairAssign (m.1 0, m.1 1) = m.1 := by
            funext i; fin_cases i <;> rfl
          rwa [relLetter, hpa]⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun m => Interpretation.Model.ext (by funext i; fin_cases i <;> rfl) }
  constructor
  · rintro ⟨e, hlet, hle⟩
    refine ⟨fun p hp => (hle ⟨p, hp⟩ ⟨p, hp⟩).2 le_rfl, ⟨{
      toEquiv := domEquiv.symm.trans e
      map_fun' := fun f => Empty.elim f
      map_rel' := fun {n} R xs => by
        cases R with
        | lt =>
          change @Structure.RelMap _ _ (wordStructure v) 2 wordLanguage.ltSymb _ ↔
            Structure.RelMap (M := I.toFOInterpretation.Model (Fin u.length))
              wordLanguage.ltSymb xs
          rw [wordStructure.relMap_ltSymb, Interpretation.relMap_model]
          change (e (domEquiv.symm (xs 0)) < e (domEquiv.symm (xs 1))) ↔
            @FirstOrder.Language.Formula.Realize _ _ (wordStructure u) _
              (I.le ⊓ ∼ (wfEq (wfVar (0, 0)) (wfVar (1, 0)) ⊓
                wfEq (wfVar (0, 1)) (wfVar (1, 1))))
              (fun p : Fin 2 × Fin 2 => (xs p.1).1 p.2)
          simp only [FirstOrder.Language.Formula.Realize, BoundedFormula.realize_inf,
            BoundedFormula.realize_not, wfEq, BoundedFormula.realize_bdEqual, wfVar,
            Term.realize_var, Sum.elim_inl]
          change (e (domEquiv.symm (xs 0)) < e (domEquiv.symm (xs 1))) ↔
            (wfSat u I.le (fun p : Fin 2 × Fin 2 => (xs p.1).1 p.2) ∧
              ¬((xs 0).1 0 = (xs 1).1 0 ∧ (xs 0).1 1 = (xs 1).1 1))
          have hpair : (fun p : Fin 2 × Fin 2 => (xs p.1).1 p.2) =
              pairPairAssign (domEquiv.symm (xs 0)).1 (domEquiv.symm (xs 1)).1 := by
            funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
          have hne_iff : (domEquiv.symm (xs 0)).1 ≠ (domEquiv.symm (xs 1)).1 ↔
              e (domEquiv.symm (xs 0)) ≠ e (domEquiv.symm (xs 1)) :=
            ⟨fun h heq => h (congrArg Subtype.val (e.injective heq)),
              fun h heq => h (congrArg e (Subtype.ext heq))⟩
          rw [hpair, ← relLe, hle, lt_iff_le_and_ne]
          refine and_congr_right fun _ => ?_
          rw [← hne_iff]
          exact (not_congr (by simp [domEquiv, Prod.ext_iff])).symm
        | letter c =>
          change @Structure.RelMap _ _ (wordStructure v) 1 (wordLanguage.letterSymb c) _ ↔
            Structure.RelMap (M := I.toFOInterpretation.Model (Fin u.length))
              (wordLanguage.letterSymb c) xs
          rw [wordStructure.relMap_letterSymb, Interpretation.relMap_model]
          simp only [toFOInterpretation]
          change v[e (domEquiv.symm (xs 0))] = c ↔
            wfSat u ((I.letter c).relabel fun i => (0, i))
              (fun p : Fin 1 × Fin 2 => (xs p.1).1 p.2)
          rw [wfSat_relabel]
          have hpa : ((fun p : Fin 1 × Fin 2 => (xs p.1).1 p.2) ∘ fun i => (0, i)) =
              pairAssign (domEquiv.symm (xs 0)).1 := by
            funext i; fin_cases i <;> rfl
          rw [hpa, ← relLetter, hlet] }⟩⟩
  · rintro ⟨hrefl, ⟨iso⟩⟩
    refine ⟨domEquiv.trans iso.toEquiv, fun p c => ?_, fun p q => ?_⟩
    · have h := iso.map_rel' (wordLanguage.letterSymb c) ![domEquiv p]
      rw [wordStructure.relMap_letterSymb, Interpretation.relMap_model] at h
      simp only [toFOInterpretation] at h
      change v[iso (domEquiv p)] = c ↔
        wfSat u ((I.letter c).relabel fun i => (0, i))
          (fun x : Fin 1 × Fin 2 => ((![domEquiv p] x.1).1 x.2)) at h
      have hsat : wfSat u ((I.letter c).relabel fun i => (0, i))
          (fun x : Fin 1 × Fin 2 => ((![domEquiv p] x.1).1 x.2)) ↔ I.relLetter u c p.1 := by
        rw [wfSat_relabel]
        have hpa : ((fun x : Fin 1 × Fin 2 => (![domEquiv p] x.1).1 x.2) ∘ fun i => (0, i)) =
            pairAssign p.1 := by funext i; fin_cases i <;> rfl
        rw [hpa]; rfl
      exact hsat.symm.trans h.symm
    · by_cases hpq : p = q
      · subst hpq; exact ⟨fun _ => le_rfl, fun _ => hrefl p.1 p.2⟩
      · have h := iso.map_rel' wordLanguage.ltSymb ![domEquiv p, domEquiv q]
        rw [wordStructure.relMap_ltSymb, Interpretation.relMap_model] at h
        change iso (domEquiv p) < iso (domEquiv q) ↔
          @FirstOrder.Language.Formula.Realize _ _ (wordStructure u) _
            (I.le ⊓ ∼ (wfEq (wfVar (0, 0)) (wfVar (1, 0)) ⊓
              wfEq (wfVar (0, 1)) (wfVar (1, 1))))
            (fun x : Fin 2 × Fin 2 => (![domEquiv p, domEquiv q] x.1).1 x.2) at h
        simp only [FirstOrder.Language.Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_not, wfEq, BoundedFormula.realize_bdEqual, wfVar,
          Term.realize_var, Sum.elim_inl] at h
        change iso (domEquiv p) < iso (domEquiv q) ↔
          (wfSat u I.le (fun x : Fin 2 × Fin 2 => (![domEquiv p, domEquiv q] x.1).1 x.2) ∧
            ¬((domEquiv p).1 0 = (domEquiv q).1 0 ∧ (domEquiv p).1 1 = (domEquiv q).1 1)) at h
        have hpa : (fun x : Fin 2 × Fin 2 => (![domEquiv p, domEquiv q] x.1).1 x.2) =
            pairPairAssign p.1 q.1 := by
          funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
        have hne1 : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ =>
          hpq (Subtype.ext (Prod.ext h1 h2))
        have hne2 : iso (domEquiv p) ≠ iso (domEquiv q) := fun heq =>
          hpq (domEquiv.injective (iso.injective heq))
        have hlt : I.relLe u p.1 q.1 ↔ iso (domEquiv p) < iso (domEquiv q) := by
          rw [hpa] at h
          exact ⟨fun h1 => h.2 ⟨h1, hne1⟩, fun h1 => (h.1 h1).1⟩
        exact hlt.trans ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hne2⟩

/-- Footnote 4 of Definition `def:fo-interp`: for any finite output alphabet `Ω`, the language of
input words `u` for which `O^I_u` is isomorphic to a word structure is first-order definable. -/
theorem isFODefinable_validDomain {Γ Ω : Type*} [Finite Ω] (I : TwoDimFOInterp Γ Ω) :
    FODefinable (show Language Γ from { u | ∃ v, I.Represents u v }) := by
  classical
  have := Fintype.ofFinite Ω
  -- Build a single FO sentence encoding the 5 clauses of `exists_represents_iff`.
  let domAt {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfFinDisj fun c => wfSubstFormula (fun i : Fin 2 => match i with | 0 => t₁ | 1 => t₂)
      (I.letter c)
  let leAt {n : ℕ} (x₁ x₂ y₁ y₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfSubstFormula (fun p : Fin 2 × Fin 2 =>
      match p with | (0, 0) => x₁ | (0, 1) => x₂ | (1, 0) => y₁ | (1, 1) => y₂) I.le
  let letAt {n : ℕ} (c : Ω) (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n)) :
      (wordLanguage Γ).BoundedFormula Empty n :=
    wfSubstFormula (fun i : Fin 2 => match i with | 0 => t₁ | 1 => t₂) (I.letter c)
  -- Clause 1: unique letter
  let φUniq : (wordLanguage Γ).Sentence := ∼ (∃' ∃' (wfFinDisj (ι := Ω × Ω) fun cd =>
    if cd.1 = cd.2 then ⊥
    else letAt cd.1 (wfBVar 0) (wfBVar 1) ⊓ letAt cd.2 (wfBVar 0) (wfBVar 1)))
  let φRefl : (wordLanguage Γ).Sentence :=
    ∀' ∀' (domAt (wfBVar 0) (wfBVar 1) ⟹ leAt (wfBVar 0) (wfBVar 1) (wfBVar 0) (wfBVar 1))
  let φAntisym : (wordLanguage Γ).Sentence :=
    ∀' ∀' ∀' ∀' (domAt (wfBVar 0) (wfBVar 1) ⟹ domAt (wfBVar 2) (wfBVar 3) ⟹
      leAt (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⟹
      leAt (wfBVar 2) (wfBVar 3) (wfBVar 0) (wfBVar 1) ⟹
      wfEq (wfBVar 0) (wfBVar 2) ⊓ wfEq (wfBVar 1) (wfBVar 3))
  let φTrans : (wordLanguage Γ).Sentence :=
    ∀' ∀' ∀' ∀' ∀' ∀' (domAt (wfBVar 0) (wfBVar 1) ⟹ domAt (wfBVar 2) (wfBVar 3) ⟹
      domAt (wfBVar 4) (wfBVar 5) ⟹
      leAt (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⟹
      leAt (wfBVar 2) (wfBVar 3) (wfBVar 4) (wfBVar 5) ⟹
      leAt (wfBVar 0) (wfBVar 1) (wfBVar 4) (wfBVar 5))
  let φTotal : (wordLanguage Γ).Sentence :=
    ∀' ∀' ∀' ∀' (domAt (wfBVar 0) (wfBVar 1) ⟹ domAt (wfBVar 2) (wfBVar 3) ⟹
      leAt (wfBVar 0) (wfBVar 1) (wfBVar 2) (wfBVar 3) ⊔
      leAt (wfBVar 2) (wfBVar 3) (wfBVar 0) (wfBVar 1))
  let φ : (wordLanguage Γ).Sentence := φUniq ⊓ (φRefl ⊓ (φAntisym ⊓ (φTrans ⊓ φTotal)))
  have hlang : WordFO.language φ = { u | ∃ v, I.Represents u v } := by
    ext u
    change u ∈ WordFO.language φ ↔ ∃ v, I.Represents u v
    rw [I.exists_represents_iff u]
    let e0 : Fin 0 → Fin u.length := Fin.elim0
    have hsat : u ∈ WordFO.language φ ↔ wfEval u φ Empty.elim e0 := by
      change (let _ := wordStructure u;
        BoundedFormula.Realize φ (default : Empty → Fin u.length) default) ↔ _
      rw [Subsingleton.elim (default : Empty → Fin u.length) Empty.elim,
        Subsingleton.elim (default : Fin 0 → Fin u.length) e0]
      rfl
    have hletAt : ∀ {n : ℕ} (c : Ω) (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
        (xs : Fin n → Fin u.length),
        wfEval u (letAt c t₁ t₂) Empty.elim xs ↔
          I.relLetter u c (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs) := by
      intro n c t₁ t₂ xs
      simp only [letAt, wfEval_wfSubstFormula, relLetter]
      refine Iff.of_eq (congrArg (wfSat u (I.letter c)) ?_)
      funext i; fin_cases i <;> rfl
    have hdomAt : ∀ {n : ℕ} (t₁ t₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
        (xs : Fin n → Fin u.length),
        wfEval u (domAt t₁ t₂) Empty.elim xs ↔
          (wfTermEval u t₁ Empty.elim xs, wfTermEval u t₂ Empty.elim xs) ∈ I.dom u := by
      intro n t₁ t₂ xs
      simp only [domAt, wfEval_wfFinDisj]
      exact exists_congr fun c => hletAt c t₁ t₂ xs
    have hleAt : ∀ {n : ℕ} (x₁ x₂ y₁ y₂ : (wordLanguage Γ).Term (Empty ⊕ Fin n))
        (xs : Fin n → Fin u.length),
        wfEval u (leAt x₁ x₂ y₁ y₂) Empty.elim xs ↔
          I.relLe u (wfTermEval u x₁ Empty.elim xs, wfTermEval u x₂ Empty.elim xs)
            (wfTermEval u y₁ Empty.elim xs, wfTermEval u y₂ Empty.elim xs) := by
      intro n x₁ x₂ y₁ y₂ xs
      simp only [leAt, wfEval_wfSubstFormula, relLe]
      refine Iff.of_eq (congrArg (wfSat u I.le) ?_)
      funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
    have hs2 : ∀ (a b : Fin u.length),
        (Fin.snoc (α := fun _ => Fin u.length)
          (Fin.snoc (α := fun _ => Fin u.length) e0 a) b) 0 = a ∧
        (Fin.snoc (α := fun _ => Fin u.length)
          (Fin.snoc (α := fun _ => Fin u.length) e0 a) b) 1 = b := by
      intro a b; exact ⟨by simp [Fin.snoc], by simp [Fin.snoc]⟩
    have hs4 : ∀ (a b c d : Fin u.length),
        let f : Fin 4 → Fin u.length :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc e0 a) b) c) d
        f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d := by
      intro a b c d; refine ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc],
        by simp [Fin.snoc]⟩
    have hs6 : ∀ (a b c d e f : Fin u.length),
        let g : Fin 6 → Fin u.length :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc e0 a) b) c) d) e) f
        g 0 = a ∧ g 1 = b ∧ g 2 = c ∧ g 3 = d ∧ g 4 = e ∧ g 5 = f := by
      intro a b c d e f
      refine ⟨by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc], by simp [Fin.snoc],
        by simp [Fin.snoc], by simp [Fin.snoc]⟩
    have h1 : wfEval u φUniq Empty.elim e0 ↔
        (∀ p ∈ I.dom u, ∀ c d, I.relLetter u c p → I.relLetter u d p → c = d) := by
      simp only [φUniq, wfEval_not, wfEval_ex, wfEval_wfFinDisj]
      constructor
      · intro h p _ c d hc hd
        by_contra hne
        refine h ⟨p.1, p.2, (c, d), ?_⟩
        simp only [hne, ↓reduceIte, wfEval_inf, hletAt, wfTermEval_wfBVar, (hs2 p.1 p.2).1,
          (hs2 p.1 p.2).2]
        exact ⟨hc, hd⟩
      · rintro h ⟨a, b, ⟨c, d⟩, hcd⟩
        by_cases heq : c = d
        · simp [heq] at hcd
        · simp only [heq, ↓reduceIte, wfEval_inf, hletAt, wfTermEval_wfBVar, (hs2 a b).1,
            (hs2 a b).2] at hcd
          exact heq (h (a, b) ⟨c, hcd.1⟩ c d hcd.1 hcd.2)
    have h2 : wfEval u φRefl Empty.elim e0 ↔ (∀ p ∈ I.dom u, I.relLe u p p) := by
      simp only [φRefl, wfEval_all, wfEval_imp, hdomAt, hleAt, wfTermEval_wfBVar, hs2]
      exact ⟨fun h p hp => h p.1 p.2 hp, fun h a b hab => h (a, b) hab⟩
    have h3 : wfEval u φAntisym Empty.elim e0 ↔
        (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q → I.relLe u q p → p = q) := by
      simp only [φAntisym, wfEval_all, wfEval_imp, wfEval_inf, hdomAt, hleAt, wfEval_wfEq,
        wfTermEval_wfBVar]
      constructor
      · intro h p hp q hq h1 h2
        have h4 := hs4 p.1 p.2 q.1 q.2
        have hres := h p.1 p.2 q.1 q.2
        simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2] at hres
        exact Prod.ext (hres hp hq h1 h2).1 (hres hp hq h1 h2).2
      · intro h a b c d
        have h4 := hs4 a b c d
        simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
        intro hab hcd h1 h2
        exact Prod.ext_iff.1 (h (a, b) hab (c, d) hcd h1 h2)
    have h4 : wfEval u φTrans Empty.elim e0 ↔
        (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, ∀ r ∈ I.dom u,
          I.relLe u p q → I.relLe u q r → I.relLe u p r) := by
      simp only [φTrans, wfEval_all, wfEval_imp, hdomAt, hleAt, wfTermEval_wfBVar]
      constructor
      · intro h p hp q hq r hr h1 h2
        have h6 := hs6 p.1 p.2 q.1 q.2 r.1 r.2
        have hres := h p.1 p.2 q.1 q.2 r.1 r.2
        simp only [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2] at hres
        exact hres hp hq hr h1 h2
      · intro h a b c d e f
        have h6 := hs6 a b c d e f
        simp only [h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2]
        intro hab hcd hef h1 h2
        exact h (a, b) hab (c, d) hcd (e, f) hef h1 h2
    have h5 : wfEval u φTotal Empty.elim e0 ↔
        (∀ p ∈ I.dom u, ∀ q ∈ I.dom u, I.relLe u p q ∨ I.relLe u q p) := by
      simp only [φTotal, wfEval_all, wfEval_imp, wfEval_sup, hdomAt, hleAt, wfTermEval_wfBVar]
      constructor
      · intro h p hp q hq
        have h4 := hs4 p.1 p.2 q.1 q.2
        have hres := h p.1 p.2 q.1 q.2
        simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2] at hres
        exact hres hp hq
      · intro h a b c d
        have h4 := hs4 a b c d
        simp only [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
        intro hab hcd
        exact h (a, b) hab (c, d) hcd
    rw [hsat]
    simp only [φ, wfEval_inf]
    exact h1.and (h2.and (h3.and (h4.and h5)))
  change FODefinable { u | ∃ v, I.Represents u v }
  rw [← hlang]
  exact WordFO.foDefinable_language φ

/-- Syntactic two-sortedness of a two-dimensional FO interpretation: in every `I_c(x₁, x₂)`,
`x₁` has sort `0` and `x₂` has sort `1`, and in `I_≤(x₁, x₂, y₁, y₂)`, `x₁, y₁` have sort `0` and
`x₂, y₂` have sort `1`, with variables of different sorts never compared (proof of
Theorem `thm:polyblind-refutation` and Remark at end of Section 5.2). -/
def IsTwoSorted {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) : Prop :=
  (∀ c : Ω, HasTwoSorted (Sum.elim id Fin.elim0) (I.letter c)) ∧
  HasTwoSorted (Sum.elim Prod.snd Fin.elim0) I.le

theorem isTwoSorted_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) :
    I.IsTwoSorted ↔
      (∀ c : Ω, HasTwoSorted (Sum.elim id Fin.elim0) (I.letter c)) ∧
      HasTwoSorted (Sum.elim Prod.snd Fin.elim0) I.le :=
  Iff.rfl

theorem mem_image_iff {Γ Ω : Type*} (I : TwoDimFOInterp Γ Ω) (v : List Ω) :
    v ∈ I.image ↔ ∃ u, I.eval u = v :=
  Iff.rfl

end TwoDimFOInterp

/-! ## `δ`-completeness and `d`-completeness (Definition `def:d-complete`) -/

/-- The erasing monoid morphism `φ : (Ω ⊕ Δ)* → Ω*` sending `.inl c ↦ [c]` and `.inr d ↦ []`. -/
def eraseRight {Ω Δ : Type*} (w : List (Ω ⊕ Δ)) : List Ω :=
  w.filterMap Sum.getLeft?

@[simp]
theorem eraseRight_nil {Ω Δ : Type*} : eraseRight ([] : List (Ω ⊕ Δ)) = [] := by rfl

@[simp]
theorem eraseRight_cons_inl {Ω Δ : Type*} (c : Ω) (w : List (Ω ⊕ Δ)) :
    eraseRight (.inl c :: w) = c :: eraseRight w := by rfl

@[simp]
theorem eraseRight_cons_inr {Ω Δ : Type*} (d : Δ) (w : List (Ω ⊕ Δ)) :
    eraseRight (.inr d :: w) = eraseRight w := by rfl

@[simp]
theorem eraseRight_append {Ω Δ : Type*} (u v : List (Ω ⊕ Δ)) :
    eraseRight (u ++ v) = eraseRight u ++ eraseRight v :=
  List.filterMap_append

@[simp]
theorem eraseRight_map_inl {Ω Δ : Type*} (u : List Ω) :
    eraseRight (u.map (Sum.inl : Ω → Ω ⊕ Δ)) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

@[simp]
theorem eraseRight_map_inr {Ω Δ : Type*} (w : List Δ) :
    eraseRight (w.map (Sum.inr : Δ → Ω ⊕ Δ)) = [] := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [ih]

/-- Interleaving a word `u : List Ω` with separator blocks `ws : Fin (u.length + 1) → List Δ`:
`w₀ u[0] w₁ u[1] ⋯ u[n-1] wₙ`. -/
def interleaveSep {Ω Δ : Type*} (u : List Ω) (ws : Fin (u.length + 1) → List Δ) : List (Ω ⊕ Δ) :=
  ((List.finRange u.length).flatMap fun i =>
      (ws i.castSucc).map Sum.inr ++ [.inl (u[i])]) ++
    (ws (Fin.last u.length)).map Sum.inr

theorem interleaveSep_eq {Ω Δ : Type*} (u : List Ω) (ws : Fin (u.length + 1) → List Δ) :
    interleaveSep u ws =
      ((List.finRange u.length).flatMap fun i =>
          (ws i.castSucc).map Sum.inr ++ [.inl (u[i])]) ++
        (ws (Fin.last u.length)).map Sum.inr := by rfl

theorem eraseRight_interleaveSep {Ω Δ : Type*} (u : List Ω) (ws : Fin (u.length + 1) → List Δ) :
    eraseRight (interleaveSep u ws) = u := by
  rw [interleaveSep, eraseRight_append, eraseRight_map_inr, List.append_nil]
  have hmap : ∀ l : List (Fin u.length),
      eraseRight (l.flatMap fun i => (ws i.castSucc).map Sum.inr ++ [.inl (u[i])]) =
        l.map fun i => u[i] := by
    intro l
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons, eraseRight_append, eraseRight_map_inr, List.nil_append,
        eraseRight_cons_inl, eraseRight_nil, List.singleton_append, List.map_cons, ih]
  rw [hmap]
  simp

/-- `L' ⊆ (Ω ⊕ Δ)*` is `δ`-complete for `L ⊆ Ω*` (Definition `def:d-complete`, item 1): every
`u ∈ L` can be interleaved with separator blocks `w₀, …, wₙ ∈ Δ*` (`n = |u|`) whose interior
blocks `w₁, …, w_{n-1}` are pairwise distinct and yield a word in `L'`. -/
def IsDeltaComplete {Ω Δ : Type*} (L : Language Ω) (L' : Language (Ω ⊕ Δ)) : Prop :=
  ∀ u ∈ L, ∃ ws : Fin (u.length + 1) → List Δ,
    (∀ i j : Fin (u.length + 1),
      0 < i.1 → i.1 < u.length → 0 < j.1 → j.1 < u.length → i ≠ j → ws i ≠ ws j) ∧
    interleaveSep u ws ∈ L'

/-- `L' ⊆ (Ω ⊕ Δ)*` is `d`-complete for `L ⊆ Ω*` (Definition `def:d-complete`, item 2): `L'` is
`δ`-complete for `L` and erasing letters from `Δ` maps `L'` surjectively onto `L`. -/
def IsDComplete {Ω Δ : Type*} (L : Language Ω) (L' : Language (Ω ⊕ Δ)) : Prop :=
  IsDeltaComplete L L' ∧ eraseRight '' L' = L

theorem isDeltaComplete_iff {Ω Δ : Type*} (L : Language Ω) (L' : Language (Ω ⊕ Δ)) :
    IsDeltaComplete L L' ↔
      ∀ u ∈ L, ∃ ws : Fin (u.length + 1) → List Δ,
        (∀ i j : Fin (u.length + 1),
          0 < i.1 → i.1 < u.length → 0 < j.1 → j.1 < u.length → i ≠ j → ws i ≠ ws j) ∧
        interleaveSep u ws ∈ L' :=
  Iff.rfl

theorem isDComplete_iff {Ω Δ : Type*} (L : Language Ω) (L' : Language (Ω ⊕ Δ)) :
    IsDComplete L L' ↔ IsDeltaComplete L L' ∧ eraseRight '' L' = L :=
  Iff.rfl

end Papers.arxiv_2301_09234
