module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuele Maschio, "Implicative models of
   intuitionistic set theory", arXiv:2301.11740, https://arxiv.org/abs/2301.11740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.TriposToTopos
public import Papers.arxiv_2301_11740.IZF
public import Papers.arxiv_2301_11740.Hierarchy

/-!
# Implicative Semantics of $\mathbf{IZF}$ in $\mathbf{W}$ and Core Lemmas (Section 4.1)

This module formalizes the interpretation $\|\varphi[\underline{x}]\| : \mathbf{W}^n \to
\mathbb{A}$ of set-theoretic formulas in $\mathbf{W} = W_\kappa^{\mathbb{A}}$, the validity
relation $\mathbf{W} \vDash \varphi[\underline{x}]$, its specialization to implicative triposes,
Heyting-valued models, and realizability models, and Section 4.1 (Lemmas 4.1 and 4.2) of
Samuele Maschio, *Implicative models of intuitionistic set theory* (`arXiv:2301.11740v1`).

## Main declarations

- **Intuitionistic set-theoretic formulas and bridge to `FirstOrder.Language.setTheory`**:
  `IntFormula`, `IntFormula.allMem`, `IntFormula.exMem`, `IntFormula.subset`, `IntFormula.alls`,
  `IntFormula.Realize`, `IntFormula.toBoundedFormula`, `IntFormula.realize_toBoundedFormula`.
- **Implicative interpretation, validity in $\mathbf{W}$, and Heyting/realizability instances**:
  `IntFormula.eval` ($\|\varphi[\underline{x}]\|$), `ValidInW`
  ($\mathbf{W} \vDash \varphi[\underline{x}]$), `SentenceValidInW` ($\mathbf{W} \vDash \varphi$),
  `boundedFormulaVal`, `ctxVal`, `validInW_iff_quotient_eq_top`,
  `validInW_iff_implicativeTripos_top`, `ofFrame_prod`, `ofFrame_sum`, `ofFrame_iExists`,
  `validInW_ofFrame_iff`, `validInW_ofCombinatoryAlgebra_iff`.
- **Lemma 4.1 (Combinator realizers for equality and membership)**: `rhoComb`, `jComb`,
  `sigmaComb`, `s1Comb`, `s2Comb`, `s3Comb`, their separator membership and inequality bounds
  (`rhoComb_le_eqVal`, `jComb_le_val_imp_memVal`, `sigmaComb_le_eqVal_symm`, `s1Comb_le`,
  `s2Comb_le`, `s3Comb_le`), and `unswappedSigmaTerm`, `not_unswappedSigmaTerm_le_eqVal_symm`.
- **Lemma 4.2 (Substitution of equals in formulas)**: `vecEqVal`, `exists_subst_term_int`,
  `exists_subst_realizer_int`.

## Source correspondence

Corresponds to `IMPLICATIVESETMODELversionesemplificata.tex`
(`arXiv:2301.11740v1`, Section 4.1, lines 155–261):

- Interpretation $\|\varphi[\underline{x}]\|$, $\mathbf{W} \vDash \varphi[\underline{x}]$, and
  coincidence with Heyting-valued and realizability models (lines 155–171): `IntFormula.eval`,
  `ValidInW`, `SentenceValidInW`, `validInW_zero_iff`, `validInW_iff_quotient_eq_top`,
  `validInW_iff_implicativeTripos_top`, `ofFrame_prod`, `ofFrame_sum`, `ofFrame_iExists`,
  `validInW_ofFrame_iff`, `validInW_ofCombinatoryAlgebra_iff`.
- Lemma 4.1 (`\label{not}`, lines 176–253): `rhoComb_le_eqVal`, `jComb_le_val_imp_memVal`,
  `sigmaComb_le_eqVal_symm`, `s1Comb_le`, `s2Comb_le`, `s3Comb_le`.
- Lemma 4.2 (`\label{subfor}`, lines 256–261): `exists_subst_term_int`,
  `exists_subst_realizer_int`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2301_11740

open CategoryTheory FirstOrder FirstOrder.Language
open scoped Cardinal

/-! ### 1. Positive Intuitionistic Formulas and Bridge to `FirstOrder.Language.setTheory` -/

section FormulaSyntax

/-- Positive intuitionistic formulas in context `[x₀, …, x_{n-1}]` over `{=, ∈}` with primitive
connectives `⊥, ⊤, ∧, ∨, →, ∀, ∃` (Section 2 of Maschio). -/
inductive IntFormula : ℕ → Type where
  /-- Falsum `⊥`. -/
  | falsum {n : ℕ} : IntFormula n
  /-- Verum `⊤`. -/
  | top {n : ℕ} : IntFormula n
  /-- Atomic equality `x_i = x_j`. -/
  | equal {n : ℕ} (i j : Fin n) : IntFormula n
  /-- Atomic membership `x_i ∈ x_j`. -/
  | mem {n : ℕ} (i j : Fin n) : IntFormula n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : IntFormula n) : IntFormula n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : IntFormula n) : IntFormula n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : IntFormula n) : IntFormula n
  /-- Universal quantification `∀ x, φ`. -/
  | all {n : ℕ} (φ : IntFormula (n + 1)) : IntFormula n
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n : ℕ} (φ : IntFormula (n + 1)) : IntFormula n
  deriving DecidableEq

namespace IntFormula

/-- Negation `¬φ := φ → ⊥`. -/
def not {n : ℕ} (φ : IntFormula n) : IntFormula n := φ.imp .falsum

theorem not_def {n : ℕ} (φ : IntFormula n) : φ.not = φ.imp .falsum := rfl

/-- Bounded universal quantification `∀ x ∈ y, φ`. -/
def allMem {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) : IntFormula n :=
  ((IntFormula.mem (Fin.last n) y.castSucc).imp φ).all

theorem allMem_def {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    IntFormula.allMem y φ = ((IntFormula.mem (Fin.last n) y.castSucc).imp φ).all := rfl

/-- Bounded existential quantification `∃ x ∈ y, φ`. -/
def exMem {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) : IntFormula n :=
  ((IntFormula.mem (Fin.last n) y.castSucc).and φ).ex

theorem exMem_def {n : ℕ} (y : Fin n) (φ : IntFormula (n + 1)) :
    IntFormula.exMem y φ = ((IntFormula.mem (Fin.last n) y.castSucc).and φ).ex := rfl

/-- Inclusion shorthand `x ⊆ y := ∀ z ∈ x, z ∈ y`. -/
def subset {n : ℕ} (x y : Fin n) : IntFormula n := allMem x (.mem (Fin.last n) y.castSucc)

theorem subset_def {n : ℕ} (x y : Fin n) :
    IntFormula.subset x y = allMem x (.mem (Fin.last n) y.castSucc) := rfl

/-- Universal closure of an `IntFormula n`. -/
def alls : ∀ {n : ℕ}, IntFormula n → IntFormula 0
  | 0, φ => φ
  | _ + 1, φ => alls φ.all

/-- Reindex free variables of an `IntFormula` along `f : Fin m → Fin k`. -/
def mapVars : ∀ {m k : ℕ}, (Fin m → Fin k) → IntFormula m → IntFormula k
  | _, _, _, .falsum => .falsum
  | _, _, _, .top => .top
  | _, _, f, .equal i j => .equal (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, f, .and φ ψ => .and (mapVars f φ) (mapVars f ψ)
  | _, _, f, .or φ ψ => .or (mapVars f φ) (mapVars f ψ)
  | _, _, f, .imp φ ψ => .imp (mapVars f φ) (mapVars f ψ)
  | _, _, f, .all φ => .all (mapVars (Fin.lastCases (Fin.last _) (fun i ↦ (f i).castSucc)) φ)
  | _, _, f, .ex φ => .ex (mapVars (Fin.lastCases (Fin.last _) (fun i ↦ (f i).castSucc)) φ)

@[simp] lemma mapVars_falsum {m k : ℕ} (f : Fin m → Fin k) :
    (IntFormula.falsum : IntFormula m).mapVars f = .falsum := rfl
@[simp] lemma mapVars_top {m k : ℕ} (f : Fin m → Fin k) :
    (IntFormula.top : IntFormula m).mapVars f = .top := rfl
@[simp] lemma mapVars_equal {m k : ℕ} (f : Fin m → Fin k) (i j : Fin m) :
    (IntFormula.equal i j).mapVars f = .equal (f i) (f j) := rfl
@[simp] lemma mapVars_mem {m k : ℕ} (f : Fin m → Fin k) (i j : Fin m) :
    (IntFormula.mem i j).mapVars f = .mem (f i) (f j) := rfl
@[simp] lemma mapVars_and {m k : ℕ} (f : Fin m → Fin k) (φ ψ : IntFormula m) :
    (φ.and ψ).mapVars f = (φ.mapVars f).and (ψ.mapVars f) := rfl
@[simp] lemma mapVars_or {m k : ℕ} (f : Fin m → Fin k) (φ ψ : IntFormula m) :
    (φ.or ψ).mapVars f = (φ.mapVars f).or (ψ.mapVars f) := rfl
@[simp] lemma mapVars_imp {m k : ℕ} (f : Fin m → Fin k) (φ ψ : IntFormula m) :
    (φ.imp ψ).mapVars f = (φ.mapVars f).imp (ψ.mapVars f) := rfl
@[simp] lemma mapVars_all {m k : ℕ} (f : Fin m → Fin k) (φ : IntFormula (m + 1)) :
    φ.all.mapVars f = (φ.mapVars (Fin.lastCases (Fin.last k) (fun i ↦ (f i).castSucc))).all := rfl
@[simp] lemma mapVars_ex {m k : ℕ} (f : Fin m → Fin k) (φ : IntFormula (m + 1)) :
    φ.ex.mapVars f = (φ.mapVars (Fin.lastCases (Fin.last k) (fun i ↦ (f i).castSucc))).ex := rfl

/-- Insert an unused variable at the end of a context of length `n`. -/
def weakenLast {n : ℕ} (φ : IntFormula n) : IntFormula (n + 1) := mapVars Fin.castSucc φ

/-- Tarskian realization of `IntFormula n` in any `FirstOrder.Language.setTheory.Structure M`. -/
def Realize {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    ∀ {n : ℕ}, IntFormula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .top, _ => True
  | _, .equal i j, xs => xs i = xs j
  | _, .mem i j, xs => Structure.RelMap FirstOrder.Language.setTheory.memSymb ![xs i, xs j]
  | _, .and φ ψ, xs => φ.Realize xs ∧ ψ.Realize xs
  | _, .or φ ψ, xs => φ.Realize xs ∨ ψ.Realize xs
  | _, .imp φ ψ, xs => φ.Realize xs → ψ.Realize xs
  | _, .all φ, xs => ∀ a : M, φ.Realize (Fin.snoc xs a)
  | _, .ex φ, xs => ∃ a : M, φ.Realize (Fin.snoc xs a)

/-- Canonical embedding of `IntFormula n` into `FirstOrder.Language.setTheory.BoundedFormula`. -/
def toBoundedFormula : ∀ {n : ℕ}, IntFormula n →
    FirstOrder.Language.setTheory.BoundedFormula Empty n
  | _, .falsum => ⊥
  | _, .top => ⊤
  | _, .equal i j => eqFormula (bvar i) (bvar j)
  | _, .mem i j => memFormula (bvar i) (bvar j)
  | _, .and φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .or φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .imp φ ψ => φ.toBoundedFormula.imp ψ.toBoundedFormula
  | _, .all φ => φ.toBoundedFormula.all
  | _, .ex φ => φ.toBoundedFormula.ex

@[simp] lemma toBoundedFormula_falsum {n : ℕ} :
    (IntFormula.falsum : IntFormula n).toBoundedFormula = ⊥ := rfl
@[simp] lemma toBoundedFormula_top {n : ℕ} :
    (IntFormula.top : IntFormula n).toBoundedFormula = ⊤ := rfl
@[simp] lemma toBoundedFormula_equal {n : ℕ} (i j : Fin n) :
    (IntFormula.equal i j).toBoundedFormula = eqFormula (bvar i) (bvar j) := rfl
@[simp] lemma toBoundedFormula_mem {n : ℕ} (i j : Fin n) :
    (IntFormula.mem i j).toBoundedFormula = memFormula (bvar i) (bvar j) := rfl
@[simp] lemma toBoundedFormula_and {n : ℕ} (φ ψ : IntFormula n) :
    (φ.and ψ).toBoundedFormula = φ.toBoundedFormula ⊓ ψ.toBoundedFormula := rfl
@[simp] lemma toBoundedFormula_or {n : ℕ} (φ ψ : IntFormula n) :
    (φ.or ψ).toBoundedFormula = φ.toBoundedFormula ⊔ ψ.toBoundedFormula := rfl
@[simp] lemma toBoundedFormula_imp {n : ℕ} (φ ψ : IntFormula n) :
    (φ.imp ψ).toBoundedFormula = φ.toBoundedFormula.imp ψ.toBoundedFormula := rfl
@[simp] lemma toBoundedFormula_all {n : ℕ} (φ : IntFormula (n + 1)) :
    φ.all.toBoundedFormula = φ.toBoundedFormula.all := rfl
@[simp] lemma toBoundedFormula_ex {n : ℕ} (φ : IntFormula (n + 1)) :
    φ.ex.toBoundedFormula = φ.toBoundedFormula.ex := rfl

/-- `toBoundedFormula` preserves Tarskian truth in every `FirstOrder.Language.setTheory` structure.
-/
@[simp] theorem realize_toBoundedFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    ∀ {n : ℕ} (φ : IntFormula n) (xs : Fin n → M),
      φ.toBoundedFormula.Realize Empty.elim xs ↔ φ.Realize xs
  | _, .falsum, _ => Iff.rfl
  | _, .top, _ | _, .equal _ _, _ | _, .mem _ _, _ => by simp [toBoundedFormula, Realize]
  | _, .and φ ψ, _ | _, .or φ ψ, _ | _, .imp φ ψ, _ => by
      simp [toBoundedFormula, Realize, realize_toBoundedFormula φ, realize_toBoundedFormula ψ]
  | _, .all φ, _ | _, .ex φ, _ => by simp [toBoundedFormula, Realize, realize_toBoundedFormula φ]

/-- `toBoundedFormula` commutes with universal closure `alls`. -/
theorem toBoundedFormula_alls : ∀ {n : ℕ} (φ : IntFormula n),
    φ.alls.toBoundedFormula = allsFormula φ.toBoundedFormula
  | 0, _ => rfl
  | _ + 1, φ => toBoundedFormula_alls φ.all

end IntFormula

end FormulaSyntax

/-! ### 2. Implicative Interpretation `‖φ[x]‖` and Validity in `W` -/

section ImplicativeInterpretation

/-- Implicative interpretation `‖φ[x₁, …, xₙ]‖ : W^n → A` (Section 4, lines 155–165). -/
noncomputable def IntFormula.eval (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ}, IntFormula n → (Fin n → WSet A κ) → A.carrier
  | _, .falsum, _ => ⊥
  | _, .top, _ => ⊤
  | _, .equal i j, α => eqVal (α i) (α j)
  | _, .mem i j, α => memVal (α i) (α j)
  | _, .and φ ψ, α => A.prod (φ.eval A α) (ψ.eval A α)
  | _, .or φ ψ, α => A.sum (φ.eval A α) (ψ.eval A α)
  | _, .imp φ ψ, α => A.imp (φ.eval A α) (ψ.eval A α)
  | _, .all φ, α => A.iForall (fun β : WSet A κ ↦ φ.eval A (Fin.snoc α β))
  | _, .ex φ, α => A.iExists (fun β : WSet A κ ↦ φ.eval A (Fin.snoc α β))

@[simp] lemma IntFormula.eval_falsum (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (α : Fin n → WSet A κ) : (IntFormula.falsum : IntFormula n).eval A α = ⊥ := rfl
@[simp] lemma IntFormula.eval_top (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (α : Fin n → WSet A κ) : (IntFormula.top : IntFormula n).eval A α = ⊤ := rfl
@[simp] lemma IntFormula.eval_equal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (i j : Fin n) (α : Fin n → WSet A κ) :
    (IntFormula.equal i j).eval A α = eqVal (α i) (α j) := rfl
@[simp] lemma IntFormula.eval_mem (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (i j : Fin n) (α : Fin n → WSet A κ) :
    (IntFormula.mem i j).eval A α = memVal (α i) (α j) := rfl
@[simp] lemma IntFormula.eval_and (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ ψ : IntFormula n) (α : Fin n → WSet A κ) :
    (φ.and ψ).eval A α = A.prod (φ.eval A α) (ψ.eval A α) := rfl
@[simp] lemma IntFormula.eval_or (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ ψ : IntFormula n) (α : Fin n → WSet A κ) :
    (φ.or ψ).eval A α = A.sum (φ.eval A α) (ψ.eval A α) := rfl
@[simp] lemma IntFormula.eval_imp (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ ψ : IntFormula n) (α : Fin n → WSet A κ) :
    (φ.imp ψ).eval A α = A.imp (φ.eval A α) (ψ.eval A α) := rfl
@[simp] lemma IntFormula.eval_all (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 1)) (α : Fin n → WSet A κ) :
    φ.all.eval A α = A.iForall (fun β : WSet A κ ↦ φ.eval A (Fin.snoc α β)) := rfl
@[simp] lemma IntFormula.eval_ex (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula (n + 1)) (α : Fin n → WSet A κ) :
    φ.ex.eval A α = A.iExists (fun β : WSet A κ ↦ φ.eval A (Fin.snoc α β)) := rfl

@[simp] theorem IntFormula.eval_mapVars (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {m k : ℕ} (f : Fin m → Fin k) (φ : IntFormula m) (α : Fin k → WSet A κ),
      (φ.mapVars f).eval A α = φ.eval A (α ∘ f)
  | _, _, _, .falsum, _ | _, _, _, .top, _ | _, _, _, .equal _ _, _ | _, _, _, .mem _ _, _ => rfl
  | _, _, f, .and φ ψ, _ | _, _, f, .or φ ψ, _ | _, _, f, .imp φ ψ, _ => by
      simp [IntFormula.mapVars, IntFormula.eval, eval_mapVars A f φ, eval_mapVars A f ψ]
  | _, _, f, .all φ, _ | _, _, f, .ex φ, _ => by
      simp only [IntFormula.mapVars, IntFormula.eval]; congr 1; ext β; rw [eval_mapVars]
      congr 1; ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

@[simp] theorem IntFormula.eval_weakenLast (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    {n : ℕ} (φ : IntFormula n) (α : Fin n → WSet A κ) (β : WSet A κ) :
    φ.weakenLast.eval A (Fin.snoc α β) = φ.eval A α := by
  rw [IntFormula.weakenLast, IntFormula.eval_mapVars]; congr 1; ext i; simp

/-- Validity `W ⊨ φ [x]` of a formula in context `[x₁, …, xₙ]` (line 166). -/
def ValidInW (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ} (φ : IntFormula n) : Prop :=
  (⨅ α : Fin n → WSet A κ, φ.eval A α) ∈ A.separator

theorem validInW_iff (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ} (φ : IntFormula n) :
    ValidInW (κ := κ) A φ ↔ (⨅ α : Fin n → WSet A κ, φ.eval A α) ∈ A.separator := Iff.rfl

/-- Validity `W ⊨ φ` of a closed sentence `φ : IntFormula 0` (line 166). -/
def SentenceValidInW (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) (φ : IntFormula 0) : Prop :=
  φ.eval A (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ)) ∈ A.separator

theorem sentenceValidInW_iff (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) (φ : IntFormula 0) :
    SentenceValidInW A κ φ ↔ φ.eval A (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ)) ∈ A.separator :=
  Iff.rfl

/-- For closed sentences, `ValidInW` coincides with `SentenceValidInW`. -/
theorem validInW_zero_iff (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) (φ : IntFormula 0) :
    ValidInW (κ := κ) A φ ↔ SentenceValidInW A κ φ := by
  have heq : (⨅ α : Fin 0 → WSet A κ, φ.eval A α) =
      φ.eval A (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ)) :=
    le_antisymm (iInf_le _ _) (le_iInf fun α ↦ by
      rw [Subsingleton.elim α (fun i : Fin 0 ↦ (Fin.elim0 i : WSet A κ))])
  simp only [ValidInW, SentenceValidInW, heq]

/-- Universal closure `φ.alls` is valid in `W` if and only if `φ` is valid in context. -/
theorem sentenceValidInW_alls_iff (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    ∀ {n : ℕ} (φ : IntFormula n),
      SentenceValidInW A κ φ.alls ↔ ValidInW (κ := κ) A φ
  | 0, φ => (validInW_zero_iff A κ φ).symm
  | n + 1, φ => by
      rw [IntFormula.alls, sentenceValidInW_alls_iff A κ φ.all]
      simp only [ValidInW, IntFormula.eval, ImplicativeAlgebra.iForall_def]
      have hbi : (⨅ α : Fin n → WSet A κ, ⨅ β : WSet A κ, φ.eval A (Fin.snoc α β)) =
          ⨅ γ : Fin (n + 1) → WSet A κ, φ.eval A γ :=
        le_antisymm (le_iInf fun γ ↦ by
          rw [← Fin.snoc_init_self γ]
          exact (iInf_le _ (Fin.init γ)).trans (iInf_le _ (γ (Fin.last n))))
          (le_iInf fun _ ↦ le_iInf fun _ ↦ iInf_le _ _)
      rw [hbi]

/-- Evaluation of `FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)` in `W`. -/
def termVal {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} {n : ℕ}
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n))
    (α : Fin n → WSet A κ) : WSet A κ :=
  match t with
  | .var (.inl e) => isEmptyElim e
  | .var (.inr i) => α i
  | .func f _ => isEmptyElim f

@[simp] lemma termVal_var_inr {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} {n : ℕ}
    (i : Fin n) (α : Fin n → WSet A κ) :
    termVal (FirstOrder.Language.Term.var (Sum.inr i)) α = α i := rfl
@[simp] lemma termVal_bvar {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}} {n : ℕ}
    (i : Fin n) (α : Fin n → WSet A κ) : termVal (bvar i) α = α i := rfl

/-- Evaluation of `FirstOrder.Language.setTheory.BoundedFormula Empty n` in `W`. -/
noncomputable def boundedFormulaVal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ}, FirstOrder.Language.setTheory.BoundedFormula Empty n →
      (Fin n → WSet A κ) → A.carrier
  | _, .falsum, _ => ⊥
  | _, .equal t₁ t₂, α => eqVal (termVal t₁ α) (termVal t₂ α)
  | _, .rel R ts, α =>
      match R with
      | .mem => memVal (termVal (ts 0) α) (termVal (ts 1) α)
  | _, .imp φ ψ, α => A.imp (boundedFormulaVal A φ α) (boundedFormulaVal A ψ α)
  | _, .all φ, α => A.iForall (fun β : WSet A κ ↦ boundedFormulaVal A φ (Fin.snoc α β))

@[simp] lemma boundedFormulaVal_falsum (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (α : Fin n → WSet A κ) :
    boundedFormulaVal A (.falsum : FirstOrder.Language.setTheory.BoundedFormula Empty n) α = ⊥ :=
  rfl
@[simp] lemma boundedFormulaVal_bot (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (α : Fin n → WSet A κ) :
    boundedFormulaVal A (⊥ : FirstOrder.Language.setTheory.BoundedFormula Empty n) α = ⊥ := rfl
@[simp] lemma boundedFormulaVal_equal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) (α : Fin n → WSet A κ) :
    boundedFormulaVal A (.equal t₁ t₂) α = eqVal (termVal t₁ α) (termVal t₂ α) := rfl
@[simp] lemma boundedFormulaVal_rel_mem (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (ts : Fin 2 → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) (α : Fin n → WSet A κ) :
    boundedFormulaVal A (.rel FirstOrder.Language.setTheory.memSymb ts) α =
      memVal (termVal (ts 0) α) (termVal (ts 1) α) := rfl
@[simp] lemma boundedFormulaVal_memFormula (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) (α : Fin n → WSet A κ) :
    boundedFormulaVal A (memFormula t₁ t₂) α = memVal (termVal t₁ α) (termVal t₂ α) := rfl
@[simp] lemma boundedFormulaVal_imp (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ ψ : FirstOrder.Language.setTheory.BoundedFormula Empty n) (α : Fin n → WSet A κ) :
    boundedFormulaVal A (φ.imp ψ) α =
      A.imp (boundedFormulaVal A φ α) (boundedFormulaVal A ψ α) := rfl
@[simp] lemma boundedFormulaVal_all (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) (α : Fin n → WSet A κ) :
    boundedFormulaVal A φ.all α =
      A.iForall (fun β : WSet A κ ↦ boundedFormulaVal A φ (Fin.snoc α β)) := rfl

/-- Conjunction of a list of context formulas `Γ` evaluated at `α : Fin n → WSet A κ`. -/
noncomputable def ctxVal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ} :
    List (FirstOrder.Language.setTheory.BoundedFormula Empty n) →
      (Fin n → WSet A κ) → A.carrier
  | [], _ => ⊤
  | φ :: Γ, α => A.prod (boundedFormulaVal A φ α) (ctxVal A Γ α)

/-- **Section 4 (line 166)**: `W ⊨ φ[x]` iff `[‖φ[x]‖]` is the maximum (`⊤`) class in the
implicative predicate quotient `Quotient (A.equivSetoid (Fin n → WSet A κ))`. -/
theorem validInW_iff_quotient_eq_top (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula n) :
    (_root_.Quotient.mk (A.equivSetoid (Fin n → WSet A κ)) (φ.eval A) :
      _root_.Quotient (A.equivSetoid (Fin n → WSet A κ))) = ⊤ ↔
      ValidInW (κ := κ) A φ := by
  rw [← top_le_iff]
  change A.entails (fun _ : Fin n → WSet A κ ↦ (⊤ : A.carrier)) (φ.eval A) ↔ ValidInW (κ := κ) A φ
  rw [A.entails_def, ← A.imp_iInf ⊤, validInW_iff]
  exact ⟨fun h ↦ A.separator_mp A.top_mem_separator h, fun h ↦ A.separator_upper
    (ImplicativeAlgebra.app_mem_separator A.kComb_mem_separator h)
    ((ImplicativeAlgebra.app_le_iff _ _ _).mp (ImplicativeAlgebra.kComb_app_app_le _ ⊤))⟩

/-- **Section 4 (line 166)**: `W ⊨ φ[x]` iff the `Shrink.{u}`-indexed predicate class of `‖φ[x]‖`
equals `⊤` in the fiber of `SetTripos.implicativeTripos A`. -/
theorem validInW_iff_implicativeTripos_top (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula n) :
    (show (SetTripos.implicativeTripos A).fiber (Fin n → Shrink.{u} (WSet A κ)) from
      _root_.Quotient.mk (A.equivSetoid _)
        (fun α ↦ φ.eval A (fun i ↦ (equivShrink.{u} (WSet A κ)).symm (α i)))) = ⊤ ↔
      ValidInW (κ := κ) A φ := by
  rw [← top_le_iff]
  change A.entails (fun _ : Fin n → Shrink.{u} (WSet A κ) ↦ (⊤ : A.carrier)) _ ↔ _
  rw [A.entails_def, ← A.imp_iInf ⊤, validInW_iff]
  have heq : (⨅ α : Fin n → Shrink.{u} (WSet A κ),
      φ.eval A (fun i ↦ (equivShrink.{u} (WSet A κ)).symm (α i))) =
      ⨅ β : Fin n → WSet A κ, φ.eval A β :=
    (Equiv.piCongrRight fun _ : Fin n ↦ (equivShrink.{u} (WSet A κ)).symm).iInf_comp (g := φ.eval A)
  rw [heq]
  exact ⟨fun h ↦ A.separator_mp A.top_mem_separator h, fun h ↦ A.separator_upper
    (ImplicativeAlgebra.app_mem_separator A.kComb_mem_separator h)
    ((ImplicativeAlgebra.app_le_iff _ _ _).mp (ImplicativeAlgebra.kComb_app_app_le _ ⊤))⟩

/-- In `ImplicativeAlgebra.ofFrame H`, implicative product coincides with frame meet `⊓`. -/
theorem ofFrame_prod (H : Type u) [Order.Frame H] (a b : H) :
    (show H from (ImplicativeAlgebra.ofFrame H).prod a b) = a ⊓ b := by
  change (⨅ x : H, (a ⇨ (b ⇨ x)) ⇨ x) = a ⊓ b
  refine le_antisymm ?_ (le_iInf fun x ↦ le_himp_iff.mpr ?_)
  · refine (iInf_le _ (a ⊓ b)).trans ?_
    rw [himp_eq_top_iff.mpr (le_himp_iff.mpr le_rfl), top_himp]
  · calc (a ⊓ b) ⊓ (a ⇨ (b ⇨ x)) = ((a ⇨ (b ⇨ x)) ⊓ a) ⊓ b := by ac_rfl
      _ ≤ (b ⇨ x) ⊓ b := inf_le_inf_right b himp_inf_le
      _ ≤ x := himp_inf_le

/-- In `ImplicativeAlgebra.ofFrame H`, implicative sum coincides with frame join `⊔`. -/
theorem ofFrame_sum (H : Type u) [Order.Frame H] (a b : H) :
    (show H from (ImplicativeAlgebra.ofFrame H).sum a b) = a ⊔ b := by
  change (⨅ x : H, (a ⇨ x) ⇨ ((b ⇨ x) ⇨ x)) = a ⊔ b
  refine le_antisymm ?_ (le_iInf fun x ↦ sup_le ?_ ?_)
  · refine (iInf_le _ (a ⊔ b)).trans ?_
    rw [himp_eq_top_iff.mpr le_sup_left, himp_eq_top_iff.mpr le_sup_right, top_himp, top_himp]
  · refine le_himp_iff.mpr (le_himp_iff.mpr ?_)
    exact (show a ⊓ (a ⇨ x) ⊓ (b ⇨ x) ≤ (a ⇨ x) ⊓ a by rw [inf_comm a]; exact inf_le_left).trans
      himp_inf_le
  · refine le_himp_iff.mpr (le_himp_iff.mpr ?_)
    exact (show b ⊓ (a ⇨ x) ⊓ (b ⇨ x) ≤ (b ⇨ x) ⊓ b by
      calc b ⊓ (a ⇨ x) ⊓ (b ⇨ x) = (a ⇨ x) ⊓ ((b ⇨ x) ⊓ b) := by ac_rfl
        _ ≤ (b ⇨ x) ⊓ b := inf_le_right).trans himp_inf_le

/-- In `ImplicativeAlgebra.ofFrame H`, implicative existential quantification coincides with `⨆`. -/
theorem ofFrame_iExists (H : Type u) [Order.Frame H] {ι : Sort*} (f : ι → H) :
    (show H from (ImplicativeAlgebra.ofFrame H).iExists f) = ⨆ i, f i := by
  change (⨅ x : H, (⨅ i, f i ⇨ x) ⇨ x) = ⨆ i, f i
  refine le_antisymm ?_ (iSup_le fun i ↦ le_iInf fun x ↦ le_himp_iff.mpr ?_)
  · refine (iInf_le _ (⨆ i, f i)).trans ?_
    have htop : (⨅ i, f i ⇨ ⨆ j, f j) = ⊤ :=
      iInf_eq_top.mpr fun i ↦ himp_eq_top_iff.mpr (le_iSup f i)
    rw [htop, top_himp]
  · calc f i ⊓ (⨅ j, f j ⇨ x) = (⨅ j, f j ⇨ x) ⊓ f i := inf_comm _ _
      _ ≤ (f i ⇨ x) ⊓ f i := inf_le_inf_right _ (iInf_le _ i)
      _ ≤ x := himp_inf_le

/-- **Section 4 (line 170)**: on `ofFrame H`, `IntFormula.eval` evaluates connectives and
quantifiers as standard Heyting-valued `⊓`, `⊔`, `⇨`, `⨅`, `⨆`. -/
theorem IntFormula.eval_ofFrame_connectives (H : Type u) [Order.Frame H] {κ : Cardinal.{u}}
    {n : ℕ} (φ ψ : IntFormula n) (χ : IntFormula (n + 1))
    (α : Fin n → WSet (ImplicativeAlgebra.ofFrame H) κ) :
    let evalH := fun {m : ℕ} (θ : IntFormula m) (β : Fin m → WSet (ImplicativeAlgebra.ofFrame H) κ)
      ↦ (show H from θ.eval (ImplicativeAlgebra.ofFrame H) β)
    evalH (φ.and ψ) α = evalH φ α ⊓ evalH ψ α ∧
      evalH (φ.or ψ) α = evalH φ α ⊔ evalH ψ α ∧
      evalH (φ.imp ψ) α = (evalH φ α ⇨ evalH ψ α) ∧
      evalH χ.all α = (⨅ β, evalH χ (Fin.snoc α β)) ∧
      evalH χ.ex α = (⨆ β, evalH χ (Fin.snoc α β)) :=
  ⟨ofFrame_prod H _ _, ofFrame_sum H _ _, rfl, rfl, ofFrame_iExists H _⟩

/-- **Section 4 (line 170)**: on `ofFrame H`, `ValidInW` holds iff every valuation evaluates to `⊤`.
-/
theorem validInW_ofFrame_iff (H : Type u) [Order.Frame H] {κ : Cardinal.{u}} {n : ℕ}
    (φ : IntFormula n) :
    ValidInW (κ := κ) (ImplicativeAlgebra.ofFrame H) φ ↔
      ∀ α : Fin n → WSet (ImplicativeAlgebra.ofFrame H) κ,
        φ.eval (ImplicativeAlgebra.ofFrame H) α = ⊤ :=
  (ImplicativeAlgebra.mem_ofFrame_separator_iff H
    (⨅ α, φ.eval (ImplicativeAlgebra.ofFrame H) α)).trans iInf_eq_top

/-- **Section 4 (lines 170–171)**: on `ofCombinatoryAlgebra R`, `ValidInW` holds iff the
intersection of realizer sets `⋂ α, ‖φ[x]‖(α)` is nonempty (`≠ ∅`). -/
theorem validInW_ofCombinatoryAlgebra_iff (R : Type u) [CombinatoryAlgebra R] {κ : Cardinal.{u}}
    {n : ℕ} (φ : IntFormula n) :
    ValidInW (κ := κ) (ImplicativeAlgebra.ofCombinatoryAlgebra R) φ ↔
      (⋂ α : Fin n → WSet (ImplicativeAlgebra.ofCombinatoryAlgebra R) κ,
        (φ.eval (ImplicativeAlgebra.ofCombinatoryAlgebra R) α : Set R)) ≠ ∅ :=
  (ImplicativeAlgebra.mem_ofCombinatoryAlgebra_separator_iff R
    (⨅ α, φ.eval (ImplicativeAlgebra.ofCombinatoryAlgebra R) α)).trans
    ((Set.iInf_eq_iInter (s := fun α ↦
      (φ.eval (ImplicativeAlgebra.ofCombinatoryAlgebra R) α : Set R))) ▸
      Set.nonempty_iff_ne_empty)

end ImplicativeInterpretation

/-! ### 3. Lemma 4.1: Combinator Realizers for Equality and Membership in `W` -/

section LemmaNot

open ImplicativeAlgebra

@[simp] private theorem isPure_shift {α : Type u} {t : LTerm α} (ht : t.IsPure) (c : ℕ) :
    (t.shift c).IsPure := by
  induction t generalizing c with
  | var _ => trivial
  | const _ => exact ht
  | app _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1 c, ih₂ ht.2 c⟩
  | lam _ ih => exact ih ht (c + 1)

@[simp] theorem paramsIn_shift {α : Type u} {S : Set α} {t : LTerm α}
    (ht : t.ParamsIn S) (c : ℕ) : (t.shift c).ParamsIn S := ht.shift c

/-- Body `f := λ r. p (λ x. e (p x r)) (λ x. e (p x r))` for reflexivity fixed-point `ρ` (line 189).
-/
def rhoBodyTerm {α : Type u} : LTerm α :=
  let branch : LTerm α :=
    .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
  .lam (.app (.app LTerm.pLam branch) branch)

lemma rhoBodyTerm_def {α : Type u} :
    (rhoBodyTerm : LTerm α) =
      let branch : LTerm α :=
        .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
      .lam (.app (.app LTerm.pLam branch) branch) := rfl

/-- Fixed-point term `ρ := Θ f` realizing `α =_W α` (line 189). -/
def rhoTerm {α : Type u} : LTerm α := .app LTerm.turingY rhoBodyTerm

/-- Realizer `ρ ∈ A.separator` for reflexivity of `=_W` (Lemma 4.1(1)). -/
noncomputable def rhoComb (A : ImplicativeAlgebra.{u}) : A.carrier :=
  rhoTerm.eval A (fun _ ↦ A.iComb)

lemma rhoComb_def (A : ImplicativeAlgebra.{u}) :
    rhoComb A = rhoTerm.eval A (fun _ ↦ A.iComb) := rfl

@[simp] theorem isPure_rhoTerm {α : Type u} : (rhoTerm : LTerm α).IsPure := by
  simp [rhoTerm, rhoBodyTerm]

/-- **Lemma 4.1(1a)**: `ρ ∈ Σ`. -/
theorem rhoComb_mem_separator (A : ImplicativeAlgebra.{u}) : rhoComb A ∈ A.separator :=
  (isPure_rhoTerm (α := A.carrier)).eval_mem_separator fun _ ↦ A.iComb_mem_separator

/-- **Lemma 4.1(1b)**: `ρ ≤ ⋀_{α ∈ W} (α =_W α)`. -/
theorem rhoComb_le_eqVal (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    rhoComb A ≤ ⨅ α : WSet A κ, eqVal α α := by
  refine le_iInf fun α ↦ ?_
  induction hRk : α.1.rank using WellFounded.induction
    (inferInstance : WellFoundedRelation Ordinal.{u}).wf generalizing α with
  | h r ih =>
    subst hRk
    let env : ℕ → A.carrier := fun _ ↦ A.iComb
    let branch : LTerm A.carrier :=
      .lam (.lam (.app (.var 0) (.app (.app LTerm.pLam (.var 1)) (.var 2))))
    have hred : rhoComb A ≤ (LTerm.app (.app LTerm.pLam branch) branch).eval A
        (fun n ↦ Nat.casesOn n (rhoComb A) env) := by
      refine ((LTerm.betaRed_turingY_app (α := A.carrier) rhoBodyTerm).eval_le env).trans ?_
      have hstep : LTerm.BetaStep (.app rhoBodyTerm rhoTerm)
          ((LTerm.app (.app LTerm.pLam branch) branch).subst0 rhoTerm) := by
        simpa [rhoBodyTerm, branch] using
          LTerm.BetaStep.beta (LTerm.app (.app LTerm.pLam branch) branch) rhoTerm
      exact (hstep.eval_le env).trans (le_of_eq (LTerm.eval_subst0 _ rhoTerm env))
    refine hred.trans ?_
    have hsub : branch.eval A (fun n ↦ Nat.casesOn n (rhoComb A) env) ≤ subsetVal α α := by
      rw [subsetVal_eq]; refine forallIntro_rule fun u ↦ lam_rule fun x hx ↦ ?_; rw [memVal_eq]
      let env' : ℕ → A.carrier := fun m ↦ Nat.casesOn m x (fun n ↦ Nat.casesOn n (rhoComb A) env)
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ val α u := hx
      have hrec : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤ eqVal u.1 u.1 :=
        ih u.1.1.rank (rank_lt_of_mem_dom u.2) u.1 rfl
      exact existsIntro_rule (f := fun t : dom α ↦ A.prod (val α t) (eqVal t.1 u.1)) u
        (pair_rule hx' hrec)
    rw [eqVal_eq]; exact pair_rule hsub hsub

/-- Realizer `j := λ x. e (p x ρ)` for `α(u) → u ∈_W α` (Lemma 4.1(2), line 200). -/
noncomputable def jComb (A : ImplicativeAlgebra.{u}) : A.carrier :=
  (LTerm.lam (.lam (.app (.var 0)
    (.app (.app LTerm.pLam (.var 1)) (.const (rhoComb A)))))).eval A (fun _ ↦ A.iComb)

/-- **Lemma 4.1(2a)**: `j ∈ Σ`. -/
theorem jComb_mem_separator (A : ImplicativeAlgebra.{u}) : jComb A ∈ A.separator :=
  LTerm.eval_mem_separator (by simp [LTerm.isPure_pLam.paramsIn, rhoComb_mem_separator A])
    fun _ ↦ A.iComb_mem_separator

/-- **Lemma 4.1(2b)**: `j ≤ ⋀_{α ∈ W} ⋀_{u ∈ ∂₀(α)} (α(u) → u ∈_W α)`. -/
theorem jComb_le_val_imp_memVal (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    jComb A ≤ ⨅ α : WSet A κ, ⨅ u : dom α, A.imp (val α u) (memVal u.1 α) := by
  refine le_iInf fun α ↦ le_iInf fun u ↦ lam_rule fun x hx ↦ ?_; rw [memVal_eq]
  have hx' : (LTerm.var 0 : LTerm A.carrier).eval A
      (fun n ↦ Nat.casesOn n x fun _ ↦ A.iComb) ≤ val α u := hx
  exact existsIntro_rule (f := fun t : dom α ↦ A.prod (val α t) (eqVal t.1 u.1)) u
    (pair_rule (s := .const (rhoComb A)) hx' ((rhoComb_le_eqVal A κ).trans (iInf_le _ u.1)))

/-- Realizer `σ := λ x. p (p₂ x) (p₁ x)` for symmetry of `=_W` (Lemma 4.1(3), line 201). -/
noncomputable def sigmaComb (A : ImplicativeAlgebra.{u}) : A.carrier :=
  (LTerm.lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0)))
    (.app LTerm.p1Lam (.var 0)))).eval A (fun _ ↦ A.iComb)

/-- **Lemma 4.1(3a)**: `σ ∈ Σ`. -/
theorem sigmaComb_mem_separator (A : ImplicativeAlgebra.{u}) : sigmaComb A ∈ A.separator :=
  LTerm.IsPure.eval_mem_separator (by simp) fun _ ↦ A.iComb_mem_separator

/-- **Lemma 4.1(3b)**: `σ ≤ ⋀_{α, β ∈ W} (α =_W β → β =_W α)`. -/
theorem sigmaComb_le_eqVal_symm (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    sigmaComb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, A.imp (eqVal α β) (eqVal β α) := by
  refine le_iInf fun α ↦ le_iInf fun β ↦ lam_rule fun _ hx ↦ ?_
  rw [eqVal_eq] at hx ⊢; exact pair_rule (snd_rule hx) (fst_rule hx)

/-- Unswapped pair term `λ x. p (p₁ x) (p₂ x)` printed in `arXiv:2301.11740v1` line 201. -/
def unswappedSigmaTerm {α : Type u} : LTerm α :=
  .lam (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0))) (.app LTerm.p2Lam (.var 0)))

private def caSing {R : Type u} [CombinatoryAlgebra R] (x : R) :
    (ofCombinatoryAlgebra R).carrier := ({x} : Set R)

private lemma caSing_le_caSing {R : Type u} [CombinatoryAlgebra R] (x y : R) :
    caSing x ≤ caSing y ↔ x = y := Set.singleton_subset_singleton

private lemma caLe_iff {R : Type u} [CombinatoryAlgebra R]
    (U V : (ofCombinatoryAlgebra R).carrier) :
    U ≤ V ↔ ∀ x : R, caSing x ≤ U → caSing x ≤ V :=
  ⟨fun h _ hx ↦ hx.trans h, fun h x hx ↦ h x (Set.singleton_subset_iff.mpr hx) rfl⟩

private lemma caSing_le_imp {R : Type u} [CombinatoryAlgebra R] (x : R)
    (U V : (ofCombinatoryAlgebra R).carrier) :
    caSing x ≤ (ofCombinatoryAlgebra R).imp U V ↔
      ∀ y : R, caSing y ≤ U → caSing (x * y) ≤ V :=
  (Set.singleton_subset_iff (a := x) (s := (ofCombinatoryAlgebra R).imp U V)).trans
    ((ImplicativeAlgebra.mem_ofCombinatoryAlgebra_imp_iff R U V x).trans
      (forall_congr' fun _ ↦ imp_congr Set.singleton_subset_iff.symm Set.singleton_subset_iff.symm))

private lemma caApp_le_iff {R : Type u} [CombinatoryAlgebra R]
    (F G Z : (ofCombinatoryAlgebra R).carrier) :
    (ofCombinatoryAlgebra R).app F G ≤ Z ↔
      ∀ f : R, caSing f ≤ F → ∀ g : R, caSing g ≤ G → caSing (f * g) ≤ Z := by
  rw [ImplicativeAlgebra.app_le_iff, caLe_iff]
  exact forall₂_congr fun f _ ↦ caSing_le_imp f G Z

private lemma caSing_eval_lam {R : Type u} [CombinatoryAlgebra R]
    {body : LTerm (ofCombinatoryAlgebra R).carrier}
    {env : ℕ → (ofCombinatoryAlgebra R).carrier} {f : R}
    (hf : caSing f ≤ (LTerm.lam body).eval (ofCombinatoryAlgebra R) env) (x : R) :
    caSing (f * x) ≤ body.eval (ofCombinatoryAlgebra R)
      (fun n ↦ Nat.casesOn n (caSing x) env) := by
  have h1 : caSing f ≤ (ofCombinatoryAlgebra R).imp (caSing x)
      (body.eval (ofCombinatoryAlgebra R) (fun n ↦ Nat.casesOn n (caSing x) env)) :=
    hf.trans (by rw [LTerm.eval_lam]; exact iInf_le _ (caSing x))
  exact ((caSing_le_imp f _ _).mp h1) x le_rfl

/-- Over any nontrivial total combinatory algebra `R`, `unswappedSigmaTerm` fails to realize
symmetry of `=_W` in `WSet (ofCombinatoryAlgebra R) κ`. -/
theorem not_unswappedSigmaTerm_le_eqVal_symm_of_nontrivial
    (R : Type u) [CombinatoryAlgebra R] [Nontrivial R] {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (hA : #(ofCombinatoryAlgebra R) < κ) :
    let A := ofCombinatoryAlgebra R
    ¬ ((unswappedSigmaTerm : LTerm A.carrier).eval A (fun _ ↦ A.iComb) ≤
      ⨅ α : WSet A κ, ⨅ β : WSet A κ, A.imp (eqVal α β) (eqVal β α)) := by
  intro A hle
  let e : WSet A κ := WSet.empty hκ
  have h1 : #({e} : Set (WSet A κ)) < Cardinal.lift.{u + 1, u} κ := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_lift_iff.mpr ((Cardinal.natCast_lt_aleph0 (n := 1)).trans hκ.aleph0_lt)
  let kR : R := CombinatoryAlgebra.kComb
  let sR : R := CombinatoryAlgebra.sComb
  let iR : R := CombinatoryAlgebra.iComb
  let α : WSet A κ := mkW hκ hA {e} h1 (fun _ ↦ caSing kR)
  let β : WSet A κ := mkW hκ hA {e} h1 (fun _ ↦ ⊤)
  have he_α : e ∈ dom α := by simp [α]
  have he_β : e ∈ dom β := by simp [β]
  have hv_β : val β ⟨e, he_β⟩ = ⊤ := val_mkW hκ hA {e} h1 _ e (by simp) he_β
  obtain ⟨j₀, hj₀_mem⟩ :=
    (ImplicativeAlgebra.mem_ofCombinatoryAlgebra_separator_iff R (jComb A)).mp
      (jComb_mem_separator A)
  have hj₀ : caSing j₀ ≤ jComb A := Set.singleton_subset_iff.mpr hj₀_mem
  have he₁ : caSing (j₀ * kR) ≤ memVal e α := by
    have hj := hj₀.trans ((jComb_le_val_imp_memVal A κ).trans
      ((iInf_le _ α).trans (iInf_le _ ⟨e, he_α⟩)))
    exact ((caSing_le_imp j₀ _ _).mp hj) kR
      (le_of_eq (val_mkW hκ hA {e} h1 _ e (by simp) he_α).symm)
  have he₀ : caSing (j₀ * kR) ≤ memVal e β := by
    have hj := hj₀.trans ((jComb_le_val_imp_memVal A κ).trans
      ((iInf_le _ β).trans (iInf_le _ ⟨e, he_β⟩)))
    exact ((caSing_le_imp j₀ _ _).mp hj) kR (hv_β.symm ▸ le_top)
  let v₀ : R := kR * (j₀ * kR)
  have hv₀ : caSing v₀ ≤ subsetVal β α := by
    rw [subsetVal_eq, ImplicativeAlgebra.iForall_def, le_iInf_iff]
    intro u; rw [caSing_le_imp]; intro x _
    have hue : u.1 = e := by simpa [β] using u.2
    rw [hue]; dsimp only [v₀]; rwa [CombinatoryAlgebra.kComb_mul_mul]
  have hnot_mem : ¬ (caSing (kR * sR) ≤ memVal e α) := by
    intro hks
    let g₀ : R := (CombinatoryAlgebra.PolyExpr.app .var (.const kR)).bracketAbstract
    have hg₀_mul : ∀ q : R, g₀ * q = q * kR :=
      CombinatoryAlgebra.PolyExpr.bracketAbstract_mul (.app .var (.const kR))
    have hg₀ : caSing g₀ ≤ ⨅ u : dom α, A.imp (A.prod (val α u) (eqVal u.1 e)) (caSing kR) := by
      rw [le_iInf_iff]; intro u; rw [caSing_le_imp]; intro q hq
      have hu_mem : u.1 ∈ ({e} : Set (WSet A κ)) := by simpa [α] using u.2
      have hvu : val α u = caSing kR := val_mkW hκ hA {e} h1 _ u.1 hu_mem u.2
      rw [hvu, ImplicativeAlgebra.prod_def] at hq
      have hk_imp : caSing kR ≤ A.imp (caSing kR) (A.imp (eqVal u.1 e) (caSing kR)) := by
        rw [caSing_le_imp]; intro a ha; rw [(caSing_le_caSing a kR).mp ha, caSing_le_imp]
        intro b _; rw [CombinatoryAlgebra.kComb_mul_mul]
      have hqk := ((caSing_le_imp q _ _).mp (hq.trans (iInf_le _ (caSing kR)))) kR hk_imp
      rwa [hg₀_mul]
    have hks' : caSing (kR * sR) ≤
        A.imp (⨅ u : dom α, A.imp (A.prod (val α u) (eqVal u.1 e)) (caSing kR)) (caSing kR) :=
      hks.trans (by rw [memVal_eq, ImplicativeAlgebra.iExists_def]; exact iInf_le _ (caSing kR))
    have hspec := ((caSing_le_imp (kR * sR) _ _).mp hks') g₀ hg₀
    rw [CombinatoryAlgebra.kComb_mul_mul, caSing_le_caSing] at hspec
    exact CombinatoryAlgebra.kComb_ne_sComb hspec.symm
  let u₀ : R := (CombinatoryAlgebra.PolyExpr.app
    (.app .var (.const (j₀ * kR))) (.const (kR * sR))).bracketAbstract
  have hu₀_mul : ∀ q : R, u₀ * q = q * (j₀ * kR) * (kR * sR) :=
    CombinatoryAlgebra.PolyExpr.bracketAbstract_mul
      (.app (.app .var (.const (j₀ * kR))) (.const (kR * sR)))
  have hu₀_U : caSing u₀ ≤ subsetVal α β := by
    rw [subsetVal_eq, ImplicativeAlgebra.iForall_def, le_iInf_iff]
    intro u; rw [caSing_le_imp]; intro x hx
    have hu_mem : u.1 ∈ ({e} : Set (WSet A κ)) := by simpa [α] using u.2
    have hue : u.1 = e := Set.mem_singleton_iff.mp hu_mem
    rw [val_mkW hκ hA {e} h1 _ u.1 hu_mem u.2, caSing_le_caSing] at hx
    rw [hx, hue, hu₀_mul, CombinatoryAlgebra.kComb_mul_mul]; exact he₀
  have hu₀_not_V : ¬ (caSing u₀ ≤ subsetVal β α) := by
    intro huV
    have huV' : caSing u₀ ≤ A.imp (val β ⟨e, he_β⟩) (memVal e α) := by
      rw [subsetVal_eq, ImplicativeAlgebra.iForall_def] at huV
      exact huV.trans (iInf_le (fun u : dom β ↦ A.imp (val β u) (memVal u.1 α)) ⟨e, he_β⟩)
    have hmem := ((caSing_le_imp u₀ _ _).mp huV') (kR * iR) (hv_β.symm ▸ le_top)
    rw [hu₀_mul, CombinatoryAlgebra.kComb_mul_mul, CombinatoryAlgebra.iComb_mul] at hmem
    exact hnot_mem hmem
  let p : R := (CombinatoryAlgebra.PolyExpr.app (.app .var (.const u₀)) (.const v₀)).bracketAbstract
  have hp_mul : ∀ q : R, p * q = q * u₀ * v₀ :=
    CombinatoryAlgebra.PolyExpr.bracketAbstract_mul (.app (.app .var (.const u₀)) (.const v₀))
  have hp_eq : caSing p ≤ eqVal α β := by
    rw [eqVal_eq, ImplicativeAlgebra.prod_def, le_iInf_iff]; intro W; rw [caSing_le_imp]
    intro f hf; rw [hp_mul]
    exact ((caSing_le_imp (f * u₀) _ _).mp (((caSing_le_imp f _ _).mp hf) u₀ hu₀_U)) v₀ hv₀
  let env : ℕ → A.carrier := fun _ ↦ A.iComb
  have hpure : (unswappedSigmaTerm : LTerm A.carrier).IsPure := by simp [unswappedSigmaTerm]
  obtain ⟨τ, hτ_mem⟩ :=
    (ImplicativeAlgebra.mem_ofCombinatoryAlgebra_separator_iff R
      ((unswappedSigmaTerm : LTerm A.carrier).eval A env)).mp
      (hpure.eval_mem_separator fun _ ↦ A.iComb_mem_separator)
  have hτ : caSing τ ≤ (unswappedSigmaTerm : LTerm A.carrier).eval A env :=
    Set.singleton_subset_iff.mpr hτ_mem
  have hτp_V : caSing (τ * p * kR) ≤ subsetVal β α := by
    have hτ_imp := hτ.trans (hle.trans ((iInf_le _ α).trans (iInf_le _ β)))
    have hτp_eq : caSing (τ * p) ≤ eqVal β α := ((caSing_le_imp τ _ _).mp hτ_imp) p hp_eq
    rw [eqVal_eq, ImplicativeAlgebra.prod_def] at hτp_eq
    have hτp : caSing (τ * p) ≤
        A.imp (A.imp (subsetVal β α) (A.imp (subsetVal α β) (subsetVal β α))) (subsetVal β α) :=
      hτp_eq.trans (iInf_le _ (subsetVal β α))
    refine ((caSing_le_imp (τ * p) _ _).mp hτp) kR ?_
    rw [caSing_le_imp]; intro v hv; rw [caSing_le_imp]; intro _ _
    rwa [CombinatoryAlgebra.kComb_mul_mul]
  have hτp_eq : τ * p * kR = u₀ := by
    let env₁ : ℕ → A.carrier := fun n ↦ Nat.casesOn n (caSing p) env
    have hbody : caSing (τ * p) ≤
        A.app (A.app (LTerm.pLam.eval A env₁) (A.app (LTerm.p1Lam.eval A env₁) (caSing p)))
          (A.app (LTerm.p2Lam.eval A env₁) (caSing p)) := caSing_eval_lam hτ p
    have hp1_sub : A.app (LTerm.p1Lam.eval A env₁) (caSing p) ≤ caSing u₀ := by
      rw [caApp_le_iff]; intro w₁ hw₁ x hx; rw [(caSing_le_caSing x p).mp hx]
      rw [LTerm.p1Lam_def] at hw₁
      have hw₁p : caSing (w₁ * p) ≤ A.app (caSing p) A.kComb := by
        refine (caSing_eval_lam hw₁ p).trans ?_
        change A.app (caSing p) (LTerm.kLam.eval A _) ≤ A.app (caSing p) A.kComb
        rw [LTerm.kLam_eval]
      refine hw₁p.trans (caApp_le_iff _ _ _ |>.mpr fun x' hx' q₁ hq₁ ↦ ?_)
      rw [(caSing_le_caSing x' p).mp hx', hp_mul]
      rw [ImplicativeAlgebra.kComb_def] at hq₁
      have hq₁' : caSing q₁ ≤ A.imp (caSing u₀) (A.imp (caSing v₀) (caSing u₀)) :=
        hq₁.trans ((iInf_le _ (caSing u₀)).trans (iInf_le _ (caSing v₀)))
      exact ((caSing_le_imp (q₁ * u₀) _ _).mp
        (((caSing_le_imp q₁ _ _).mp hq₁') u₀ le_rfl)) v₀ le_rfl
    have hp2_sub : A.app (LTerm.p2Lam.eval A env₁) (caSing p) ≤ caSing v₀ := by
      rw [caApp_le_iff]; intro w₂ hw₂ x hx; rw [(caSing_le_caSing x p).mp hx]
      rw [LTerm.p2Lam_def] at hw₂
      have hw₂p : caSing (w₂ * p) ≤ A.app (caSing p) (LTerm.kbarLam.eval A
          (fun n ↦ Nat.casesOn n (caSing p) env₁)) := caSing_eval_lam hw₂ p
      refine hw₂p.trans (caApp_le_iff _ _ _ |>.mpr fun x' hx' q₂ hq₂ ↦ ?_)
      rw [(caSing_le_caSing x' p).mp hx', hp_mul]
      rw [LTerm.kbarLam_def] at hq₂
      exact caSing_eval_lam (caSing_eval_lam hq₂ u₀) v₀
    have hprod : caSing (τ * p) ≤ A.prod (caSing u₀) (caSing v₀) :=
      (hbody.trans ((ImplicativeAlgebra.app_mono_left
        (ImplicativeAlgebra.app_mono_right hp1_sub)).trans
        (ImplicativeAlgebra.app_mono_right hp2_sub))).trans
        (pair_rule (t := .const (caSing u₀)) (s := .const (caSing v₀)) (env := env₁) le_rfl le_rfl)
    rw [ImplicativeAlgebra.prod_def] at hprod
    have himp : caSing (τ * p) ≤
        A.imp (A.imp (caSing u₀) (A.imp (caSing v₀) (caSing u₀))) (caSing u₀) :=
      hprod.trans (iInf_le _ (caSing u₀))
    have hk_uv : caSing kR ≤ A.imp (caSing u₀) (A.imp (caSing v₀) (caSing u₀)) := by
      rw [caSing_le_imp]; intro a ha; rw [(caSing_le_caSing a u₀).mp ha, caSing_le_imp]
      intro b hb; rw [(caSing_le_caSing b v₀).mp hb, CombinatoryAlgebra.kComb_mul_mul]
    exact (caSing_le_caSing _ _).mp (((caSing_le_imp (τ * p) _ _).mp himp) kR hk_uv)
  exact hu₀_not_V (hτp_eq ▸ hτp_V)

open scoped EngelerBasis in
/-- **Counterexample to Lemma 4.1(3) line 201 (`arXiv:2301.11740v1`)**: in the combinatory
realizability model over Engeler's graph algebra `Set (EngelerBasis PUnit)`, the unswapped term
`λ x. p (p₁ x) (p₂ x)` does not realize symmetry of `=_W`. -/
theorem not_unswappedSigmaTerm_le_eqVal_symm {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible)
    (hA : #(ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{u + 1}))) < κ) :
    let A := ofCombinatoryAlgebra (Set (EngelerBasis PUnit.{u + 1}))
    ¬ ((unswappedSigmaTerm : LTerm A.carrier).eval A (fun _ ↦ A.iComb) ≤
      ⨅ α : WSet A κ, ⨅ β : WSet A κ, A.imp (eqVal α β) (eqVal β α)) := by
  have : Nontrivial (Set (EngelerBasis PUnit.{u + 1})) := ⟨⟨_, _, EngelerBasis.kSet_ne_sSet⟩⟩
  exact not_unswappedSigmaTerm_le_eqVal_symm_of_nontrivial
    (Set (EngelerBasis PUnit.{u + 1})) hκ hA

/-- Step `s₃ ↦ s₂` from Lemma 4.1(4–6) (line 218):
`λ x. (p₂ x) (λ y. e (p (p₁ y) (s₃ (p (p₁ x) (p₂ y)))))`. -/
def s2OfTerm {α : Type u} (s3 : LTerm α) : LTerm α :=
  let s3' := ((s3.shift 0).shift 0).shift 0
  let arg := .app (.app LTerm.pLam (.app LTerm.p1Lam (.var 2))) (.app LTerm.p2Lam (.var 1))
  let body := .lam (.app (.var 0)
    (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) (.app s3' arg)))
  .lam (.app (.app LTerm.p2Lam (.var 0)) (.lam body))

/-- Step `s₂ ↦ s₁` from Lemma 4.1(4–6) (line 232):
`λ x. (p₂ x) (λ y. s₂ (p (p₂ y) ((p₁ (p₁ x)) (p₁ y))))`. -/
def s1OfTerm {α : Type u} (s2 : LTerm α) : LTerm α :=
  let s2' := (s2.shift 0).shift 0
  let sub := .app (.app LTerm.p1Lam (.app LTerm.p1Lam (.var 1))) (.app LTerm.p1Lam (.var 0))
  let arg := .app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0))) sub
  .lam (.app (.app LTerm.p2Lam (.var 0)) (.lam (.app s2' arg)))

/-- Half-inclusion step `h(s₁)` for `s₁ ↦ s₃` (lines 236–248):
`λ x. λ y. s₁ (p (p₂ x) ((p₁ (p₂ x)) y))`. -/
def s3HalfOfTerm {α : Type u} (s1 : LTerm α) : LTerm α :=
  let s1' := (s1.shift 0).shift 0
  let sub := .app (.app LTerm.p1Lam (.app LTerm.p2Lam (.var 1))) (.var 0)
  let arg := .app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) sub
  .lam (.lam (.app s1' arg))

/-- Step `s₁ ↦ s₃` from Lemma 4.1(4–6) (line 248):
`λ x. p (h(s₁) x) (h(s₁) (p (σ (p₂ x)) (σ (p₁ x))))`. -/
def s3OfTerm {α : Type u} (s1 : LTerm α) : LTerm α :=
  let sig : LTerm α :=
    .lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0))) (.app LTerm.p1Lam (.var 0)))
  let h := (s3HalfOfTerm s1).shift 0
  let swapped := .app (.app LTerm.pLam (.app sig (.app LTerm.p2Lam (.var 0))))
    (.app sig (.app LTerm.p1Lam (.var 0)))
  .lam (.app (.app LTerm.pLam (.app h (.var 0))) (.app h swapped))

/-- Pure fixed-point term `s₁ := Θ (λ s. s1Of (s2Of (s3Of s)))` (line 250). -/
def s1Term {α : Type u} : LTerm α :=
  .app LTerm.turingY (.lam (s1OfTerm (s2OfTerm (s3OfTerm (.var 0)))))

/-- Pure term `s₃ := s3Of s₁` (line 250). -/
def s3Term {α : Type u} : LTerm α := s3OfTerm s1Term

/-- Pure term `s₂ := s2Of s₃` (line 250). -/
def s2Term {α : Type u} : LTerm α := s2OfTerm s3Term

private theorem isPure_s2OfTerm {α : Type u} {t : LTerm α} (ht : t.IsPure) :
    (s2OfTerm t).IsPure := by
  simp [s2OfTerm, isPure_shift (isPure_shift (isPure_shift ht 0) 0) 0]

private theorem isPure_s1OfTerm {α : Type u} {t : LTerm α} (ht : t.IsPure) :
    (s1OfTerm t).IsPure := by
  simp [s1OfTerm, isPure_shift (isPure_shift ht 0) 0]

private theorem isPure_s3OfTerm {α : Type u} {t : LTerm α} (ht : t.IsPure) :
    (s3OfTerm t).IsPure := by
  have hh : (s3HalfOfTerm t).IsPure := by simp [s3HalfOfTerm, isPure_shift (isPure_shift ht 0) 0]
  simp [s3OfTerm, isPure_shift hh 0]

theorem isPure_s1Term {α : Type u} : (s1Term : LTerm α).IsPure :=
  ⟨LTerm.isPure_turingY, isPure_s1OfTerm (isPure_s2OfTerm (isPure_s3OfTerm trivial))⟩

theorem isPure_s3Term {α : Type u} : (s3Term : LTerm α).IsPure := isPure_s3OfTerm isPure_s1Term

theorem isPure_s2Term {α : Type u} : (s2Term : LTerm α).IsPure := isPure_s2OfTerm isPure_s3Term

/-- Realizer `s₁ ∈ A.separator` for `α =_W β × γ ∈_W α → γ ∈_W β` (Lemma 4.1(4)). -/
noncomputable def s1Comb (A : ImplicativeAlgebra.{u}) : A.carrier := s1Term.eval A (fun _ ↦ A.iComb)

/-- Realizer `s₂ ∈ A.separator` for `α =_W β × α ∈_W γ → β ∈_W γ` (Lemma 4.1(5)). -/
noncomputable def s2Comb (A : ImplicativeAlgebra.{u}) : A.carrier := s2Term.eval A (fun _ ↦ A.iComb)

/-- Realizer `s₃ ∈ A.separator` for `α =_W β × γ =_W α → γ =_W β` (Lemma 4.1(6)). -/
noncomputable def s3Comb (A : ImplicativeAlgebra.{u}) : A.carrier := s3Term.eval A (fun _ ↦ A.iComb)

/-- **Lemma 4.1(4a)**: `s₁ ∈ Σ`. -/
theorem s1Comb_mem_separator (A : ImplicativeAlgebra.{u}) : s1Comb A ∈ A.separator :=
  isPure_s1Term.eval_mem_separator fun _ ↦ A.iComb_mem_separator

/-- **Lemma 4.1(5a)**: `s₂ ∈ Σ`. -/
theorem s2Comb_mem_separator (A : ImplicativeAlgebra.{u}) : s2Comb A ∈ A.separator :=
  isPure_s2Term.eval_mem_separator fun _ ↦ A.iComb_mem_separator

/-- **Lemma 4.1(6a)**: `s₃ ∈ Σ`. -/
theorem s3Comb_mem_separator (A : ImplicativeAlgebra.{u}) : s3Comb A ∈ A.separator :=
  isPure_s3Term.eval_mem_separator fun _ ↦ A.iComb_mem_separator

private theorem s2OfTerm_eval_le {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (s3 : LTerm A.carrier) (env : ℕ → A.carrier) (α β γ : WSet A κ)
    (hs3 : ∀ u : dom γ,
      s3.eval A env ≤ A.imp (A.prod (eqVal α β) (eqVal u.1 α)) (eqVal u.1 β)) :
    (s2OfTerm s3).eval A env ≤ A.imp (A.prod (eqVal α β) (memVal α γ)) (memVal β γ) := by
  refine lam_rule fun x hx ↦ ?_
  have hmem : (LTerm.app LTerm.p2Lam (.var 0)).eval A (fun n ↦ Nat.casesOn n x env) ≤
      memVal α γ := snd_rule hx
  rw [memVal_eq] at hmem ⊢
  refine existsElim_rule hmem fun u y hy ↦ ?_
  let env' : ℕ → A.carrier := fun n ↦ Nat.casesOn n y (fun m ↦ Nat.casesOn m x env)
  have hx' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤ A.prod (eqVal α β) (memVal α γ) := hx
  have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ A.prod (val γ u) (eqVal u.1 α) := hy
  have hs3' : ((s3.shift 0).shift 0).eval A env' ≤
      A.imp (A.prod (eqVal α β) (eqVal u.1 α)) (eqVal u.1 β) := by
    rw [LTerm.eval_shift, LTerm.eval_shift]; exact hs3 u
  have heq : (LTerm.app ((s3.shift 0).shift 0)
      (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) (.app LTerm.p2Lam (.var 0)))).eval A
      env' ≤ eqVal u.1 β := app_rule hs3' (pair_rule (fst_rule hx') (snd_rule hy'))
  exact existsIntro_rule (f := fun t : dom γ ↦ A.prod (val γ t) (eqVal t.1 β)) u
    (pair_rule (fst_rule hy') heq)

private theorem s1OfTerm_eval_le {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (s2 : LTerm A.carrier) (env : ℕ → A.carrier) (α β γ : WSet A κ)
    (hs2 : ∀ u : dom α,
      s2.eval A env ≤ A.imp (A.prod (eqVal u.1 γ) (memVal u.1 β)) (memVal γ β)) :
    (s1OfTerm s2).eval A env ≤ A.imp (A.prod (eqVal α β) (memVal γ α)) (memVal γ β) := by
  refine lam_rule fun x hx ↦ ?_
  have hmem : (LTerm.app LTerm.p2Lam (.var 0)).eval A (fun n ↦ Nat.casesOn n x env) ≤
      memVal γ α := snd_rule hx
  rw [memVal_eq] at hmem
  refine existsElim_rule hmem fun u y hy ↦ ?_
  let env' : ℕ → A.carrier := fun n ↦ Nat.casesOn n y (fun m ↦ Nat.casesOn m x env)
  have hx' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤ A.prod (eqVal α β) (memVal γ α) := hx
  have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ A.prod (val α u) (eqVal u.1 γ) := hy
  have hsub : (LTerm.app LTerm.p1Lam (.app LTerm.p1Lam (.var 1))).eval A env' ≤
      A.imp (val α u) (memVal u.1 β) := by
    have heq0 : (LTerm.app LTerm.p1Lam (.var 1)).eval A env' ≤ eqVal α β := fst_rule hx'
    rw [eqVal_eq] at heq0
    have h1 := fst_rule heq0; rw [subsetVal_eq] at h1; exact forallElim_rule h1 u
  have hs2' : ((s2.shift 0).shift 0).eval A env' ≤
      A.imp (A.prod (eqVal u.1 γ) (memVal u.1 β)) (memVal γ β) := by
    rw [LTerm.eval_shift, LTerm.eval_shift]; exact hs2 u
  exact app_rule hs2' (pair_rule (snd_rule hy') (app_rule hsub (fst_rule hy')))

private theorem s3HalfOfTerm_eval_le {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (s1 : LTerm A.carrier) (env : ℕ → A.carrier) (α β γ : WSet A κ)
    (hs1 : ∀ u : dom γ,
      s1.eval A env ≤ A.imp (A.prod (eqVal α β) (memVal u.1 α)) (memVal u.1 β)) :
    (s3HalfOfTerm s1).eval A env ≤ A.imp (A.prod (eqVal α β) (eqVal γ α)) (subsetVal γ β) := by
  refine lam_rule fun x hx ↦ ?_; rw [subsetVal_eq]
  refine forallIntro_rule fun u ↦ lam_rule fun y hy ↦ ?_
  let env' : ℕ → A.carrier := fun n ↦ Nat.casesOn n y (fun m ↦ Nat.casesOn m x env)
  have hx' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤ A.prod (eqVal α β) (eqVal γ α) := hx
  have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ val γ u := hy
  have hsub : (LTerm.app LTerm.p1Lam (.app LTerm.p2Lam (.var 1))).eval A env' ≤
      A.imp (val γ u) (memVal u.1 α) := by
    have heq0 : (LTerm.app LTerm.p2Lam (.var 1)).eval A env' ≤ eqVal γ α := snd_rule hx'
    rw [eqVal_eq] at heq0
    have h1 := fst_rule heq0; rw [subsetVal_eq] at h1; exact forallElim_rule h1 u
  have hs1' : ((s1.shift 0).shift 0).eval A env' ≤
      A.imp (A.prod (eqVal α β) (memVal u.1 α)) (memVal u.1 β) := by
    rw [LTerm.eval_shift, LTerm.eval_shift]; exact hs1 u
  exact app_rule hs1' (@pair_rule A _ _ env' _ _ (fst_rule hx') (app_rule hsub hy'))

private theorem s3OfTerm_eval_le {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (s1 : LTerm A.carrier) (env : ℕ → A.carrier) (α β γ : WSet A κ)
    (hs1a : ∀ u : dom γ,
      s1.eval A env ≤ A.imp (A.prod (eqVal α β) (memVal u.1 α)) (memVal u.1 β))
    (hs1b : ∀ u : dom β,
      s1.eval A env ≤ A.imp (A.prod (eqVal α γ) (memVal u.1 α)) (memVal u.1 γ)) :
    (s3OfTerm s1).eval A env ≤ A.imp (A.prod (eqVal α β) (eqVal γ α)) (eqVal γ β) := by
  refine lam_rule fun x hx ↦ ?_; rw [eqVal_eq]
  have hh1 : ((s3HalfOfTerm s1).shift 0).eval A (fun n ↦ Nat.casesOn n x env) ≤
      A.imp (A.prod (eqVal α β) (eqVal γ α)) (subsetVal γ β) := by
    rw [LTerm.eval_shift]; exact s3HalfOfTerm_eval_le s1 env α β γ hs1a
  have hh2 : ((s3HalfOfTerm s1).shift 0).eval A (fun n ↦ Nat.casesOn n x env) ≤
      A.imp (A.prod (eqVal α γ) (eqVal β α)) (subsetVal β γ) := by
    rw [LTerm.eval_shift]; exact s3HalfOfTerm_eval_le s1 env α γ β hs1b
  have hsig : ∀ (p q : WSet A κ),
      (LTerm.lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0)))
        (.app LTerm.p1Lam (.var 0))) : LTerm A.carrier).eval A
        (fun n ↦ Nat.casesOn n x env) ≤ A.imp (eqVal p q) (eqVal q p) := fun _ _ ↦
    lam_rule fun _ hz ↦ by rw [eqVal_eq] at hz ⊢; exact pair_rule (snd_rule hz) (fst_rule hz)
  exact pair_rule (app_rule hh1 hx) (app_rule hh2
    (pair_rule (app_rule (hsig γ α) (snd_rule hx)) (app_rule (hsig α β) (fst_rule hx))))

private noncomputable def sort3 (a b c : Ordinal.{u}) :
    Ordinal.{u} × Ordinal.{u} × Ordinal.{u} :=
  (max a (max b c), max (min a b) (max (min b c) (min a c)), min a (min b c))

private abbrev Ord3Lex :=
  Prod.Lex (fun x y : Ordinal.{u} ↦ x < y)
    (Prod.Lex (fun x y : Ordinal.{u} ↦ x < y) (fun x y : Ordinal.{u} ↦ x < y))

private theorem ord3Lex_trans {x y z : Ordinal.{u} × Ordinal.{u} × Ordinal.{u}}
    (hxy : Ord3Lex x y) (hyz : Ord3Lex y z) : Ord3Lex x z := by
  rcases hxy with ⟨_, _, h1⟩ | ⟨_, ⟨_, _, h1'⟩ | ⟨_, h1'⟩⟩ <;>
    rcases hyz with ⟨_, _, h2⟩ | ⟨_, ⟨_, _, h2'⟩ | ⟨_, h2'⟩⟩
  · exact Prod.Lex.left _ _ (h1.trans h2)
  · exact Prod.Lex.left _ _ h1
  · exact Prod.Lex.left _ _ h1
  · exact Prod.Lex.left _ _ h2
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (h1'.trans h2'))
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h1')
  · exact Prod.Lex.left _ _ h2
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h2')
  · exact Prod.Lex.right _ (Prod.Lex.right _ (h1'.trans h2'))

private theorem sort3_cases (a b c : Ordinal.{u}) :
    (c ≤ b ∧ b ≤ a ∧ sort3 a b c = (a, b, c)) ∨ (b ≤ c ∧ c ≤ a ∧ sort3 a b c = (a, c, b)) ∨
    (c ≤ a ∧ a ≤ b ∧ sort3 a b c = (b, a, c)) ∨ (a ≤ c ∧ c ≤ b ∧ sort3 a b c = (b, c, a)) ∨
    (b ≤ a ∧ a ≤ c ∧ sort3 a b c = (c, a, b)) ∨ (a ≤ b ∧ b ≤ c ∧ sort3 a b c = (c, b, a)) := by
  rcases le_total b c with hbc | hcb <;> rcases le_total a b with hab | hba <;>
    rcases le_total a c with hac | hca
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hab, hbc, by simp [sort3, hab, hbc, hac]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hab, hbc, by simp [sort3, hab, hbc, hab.trans hbc]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hba, hac, by simp [sort3, hba, hac, hbc]⟩))))
  · exact Or.inr (Or.inl ⟨hbc, hca, by simp [sort3, hbc, hca, hba]⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, hcb, by simp [sort3, hac, hcb, hab]⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hca, hab, by simp [sort3, hca, hab, hcb]⟩))
  · exact Or.inl ⟨hcb, hba, by simp [sort3, hcb, hba, hcb.trans hba]⟩
  · exact Or.inl ⟨hcb, hba, by simp [sort3, hcb, hba, hca]⟩

private theorem sort3_comm_23 (a b c : Ordinal.{u}) : sort3 a c b = sort3 a b c := by
  dsimp [sort3]; refine Prod.ext (by rw [max_comm c b]) (Prod.ext ?_ (by rw [min_comm c b]))
  dsimp only; rw [min_comm c b, min_comm a c, min_comm a b]; ac_rfl

private theorem sort3_cyc (a b c : Ordinal.{u}) : sort3 c a b = sort3 a b c := by
  dsimp [sort3]; refine Prod.ext (by rw [max_comm c, max_assoc]) (Prod.ext ?_ ?_)
  · dsimp only; rw [min_comm c a, min_comm c b, ← max_assoc, max_comm (max (min a c) (min a b)),
      max_comm (min a c) (min a b)]
    exact max_left_comm (min b c) (min a b) (min a c)
  · dsimp only; rw [min_comm c (min a b), min_assoc]

private theorem sort3_comm_12 (a b c : Ordinal.{u}) : sort3 b a c = sort3 a b c :=
  (sort3_comm_23 b a c).symm.trans (sort3_cyc b c a).symm

private theorem sort3_lt_of_lt_left {a' a b c : Ordinal.{u}} (h : a' < a) :
    Ord3Lex (sort3 a' b c) (sort3 a b c) := by
  have h1 : (sort3 a' b c).1 ≤ (sort3 a b c).1 := max_le_max_right _ h.le
  have h2 : (sort3 a' b c).2.1 ≤ (sort3 a b c).2.1 :=
    max_le_max (min_le_min_right _ h.le) (max_le_max_left _ (min_le_min_right _ h.le))
  have h3 : (sort3 a' b c).2.2 ≤ (sort3 a b c).2.2 := min_le_min_right _ h.le
  rcases lt_or_eq_of_le h1 with h1lt | h1eq
  · exact Prod.Lex.left _ _ h1lt
  · rcases lt_or_eq_of_le h2 with h2lt | h2eq
    · change Ord3Lex ((sort3 a' b c).1, (sort3 a' b c).2) ((sort3 a b c).1, (sort3 a b c).2)
      rw [h1eq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ h2lt)
    · rcases lt_or_eq_of_le h3 with h3lt | h3eq
      · change Ord3Lex ((sort3 a' b c).1, (sort3 a' b c).2.1, (sort3 a' b c).2.2)
          ((sort3 a b c).1, (sort3 a b c).2.1, (sort3 a b c).2.2)
        rw [h1eq, h2eq]; exact Prod.Lex.right _ (Prod.Lex.right _ h3lt)
      · exfalso
        rcases sort3_cases a' b c with ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ |
          ⟨_, _, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;>
        rcases sort3_cases a b c with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ |
          ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
        rw [e', e] at h1eq h2eq h3eq <;> dsimp at h1eq h2eq h3eq <;> subst_vars <;>
        exact lt_irrefl _ h

private theorem sort3_lt_of_lt_middle {a b' b c : Ordinal.{u}} (h : b' < b) :
    Ord3Lex (sort3 a b' c) (sort3 a b c) := by
  rw [← sort3_comm_12 a b' c, ← sort3_comm_12 a b c]; exact sort3_lt_of_lt_left h

private theorem sort3_lt_of_lt_right {a b c' c : Ordinal.{u}} (h : c' < c) :
    Ord3Lex (sort3 a b c') (sort3 a b c) := by
  rw [← sort3_cyc a b c', ← sort3_cyc a b c]; exact sort3_lt_of_lt_left h

private theorem s1Term_eval_le (A : ImplicativeAlgebra.{u}) (env : ℕ → A.carrier) :
    (s1Term : LTerm A.carrier).eval A env ≤
      (s1OfTerm (s2OfTerm (s3OfTerm (.var 0)))).eval A
        (fun n ↦ Nat.casesOn n ((s1Term : LTerm A.carrier).eval A env) env) := by
  let g : LTerm A.carrier := .lam (s1OfTerm (s2OfTerm (s3OfTerm (.var 0))))
  refine ((LTerm.betaRed_turingY_app (α := A.carrier) g).eval_le env).trans ?_
  have hred2 : LTerm.BetaRed (.app g (s1Term : LTerm A.carrier))
      ((s1OfTerm (s2OfTerm (s3OfTerm (.var 0)))).subst0 (s1Term : LTerm A.carrier)) :=
    Relation.ReflTransGen.single
      (LTerm.BetaStep.beta (s1OfTerm (s2OfTerm (s3OfTerm (.var 0)))) s1Term)
  exact (hred2.eval_le env).trans
    (le_of_eq (LTerm.eval_subst0 (s1OfTerm (s2OfTerm (s3OfTerm (.var 0)))) s1Term env))

private noncomputable def wRank {A : ImplicativeAlgebra.{u}} {κ : Cardinal.{u}}
    (x : WSet A κ) : Ordinal.{u} := x.1.rank

/-- Simultaneous well-founded induction establishing Lemma 4.1(4), (5), and (6) together via the
sorted rank triple `sort3 (rk α) (rk β) (rk γ)`. -/
theorem s123Comb_le (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    (s1Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (memVal γ α)) (memVal γ β)) ∧
    (s2Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (memVal α γ)) (memVal β γ)) ∧
    (s3Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (eqVal γ α)) (eqVal γ β)) := by
  let meas : WSet A κ × WSet A κ × WSet A κ × Fin 3 →
      (Ordinal.{u} × Ordinal.{u} × Ordinal.{u}) × Fin 3 :=
    fun p ↦ (sort3 (wRank p.1) (wRank p.2.1) (wRank p.2.2.1), p.2.2.2)
  let R := InvImage (Prod.Lex Ord3Lex (· < ·)) meas
  have hwf : WellFounded R :=
    InvImage.wf meas (WellFounded.prod_lex
      (WellFounded.prod_lex (inferInstance : WellFoundedRelation Ordinal.{u}).wf
        (WellFounded.prod_lex (inferInstance : WellFoundedRelation Ordinal.{u}).wf
          (inferInstance : WellFoundedRelation Ordinal.{u}).wf))
      (inferInstance : WellFoundedRelation (Fin 3)).wf)
  let P : WSet A κ × WSet A κ × WSet A κ × Fin 3 → Prop := fun p ↦
    match p.2.2.2 with
    | ⟨0, _⟩ =>
      s1Comb A ≤ A.imp (A.prod (eqVal p.1 p.2.1) (memVal p.2.2.1 p.1)) (memVal p.2.2.1 p.2.1)
    | ⟨1, _⟩ =>
      s2Comb A ≤ A.imp (A.prod (eqVal p.1 p.2.1) (memVal p.1 p.2.2.1)) (memVal p.2.1 p.2.2.1)
    | ⟨2, _⟩ =>
      s3Comb A ≤ A.imp (A.prod (eqVal p.1 p.2.1) (eqVal p.2.2.1 p.1)) (eqVal p.2.2.1 p.2.1)
  have hmain : ∀ p, P p := fun p₀ ↦ hwf.induction p₀ fun p ih ↦ by
    rcases p with ⟨α, β, γ, ⟨tag, htag⟩⟩
    have htag' : tag = 0 ∨ tag = 1 ∨ tag = 2 := by omega
    rcases htag' with rfl | rfl | rfl
    · dsimp [P, s1Comb]; let env : ℕ → A.carrier := fun _ ↦ A.iComb
      let env₁ : ℕ → A.carrier := fun n ↦ Nat.casesOn n ((s1Term : LTerm A.carrier).eval A env) env
      refine (s1Term_eval_le A env).trans
        (s1OfTerm_eval_le (s2OfTerm (s3OfTerm (.var 0))) env₁ α β γ fun u ↦ ?_)
      refine s2OfTerm_eval_le (s3OfTerm (.var 0)) env₁ u.1 γ β fun v ↦ ?_
      refine s3OfTerm_eval_le (.var 0) env₁ u.1 γ v.1 (fun w ↦ ?_) (fun w ↦ ?_)
      · refine ih (u.1, γ, w.1, ⟨0, by decide⟩) (Prod.Lex.left _ _ ?_)
        dsimp [meas]; rw [sort3_comm_23 (wRank u.1) (wRank w.1) (wRank γ)]
        exact ord3Lex_trans (sort3_lt_of_lt_left (rank_lt_of_mem_dom u.2))
          (sort3_lt_of_lt_middle ((rank_lt_of_mem_dom w.2).trans (rank_lt_of_mem_dom v.2)))
      · refine ih (u.1, v.1, w.1, ⟨0, by decide⟩) (Prod.Lex.left _ _ ?_)
        dsimp [meas]
        exact ord3Lex_trans (sort3_lt_of_lt_left (rank_lt_of_mem_dom u.2))
          (ord3Lex_trans (sort3_lt_of_lt_middle (rank_lt_of_mem_dom v.2))
            (sort3_lt_of_lt_right (rank_lt_of_mem_dom w.2)))
    · dsimp [P, s2Comb, s2Term]; refine s2OfTerm_eval_le _ (fun _ ↦ A.iComb) α β γ fun u ↦ ?_
      exact ih (α, β, u.1, ⟨2, by decide⟩)
        (Prod.Lex.left _ _ (by dsimp [meas]; exact sort3_lt_of_lt_right (rank_lt_of_mem_dom u.2)))
    · dsimp [P, s3Comb, s3Term]
      refine s3OfTerm_eval_le _ (fun _ ↦ A.iComb) α β γ (fun u ↦ ?_) (fun u ↦ ?_)
      · exact ih (α, β, u.1, ⟨0, by decide⟩)
          (Prod.Lex.left _ _ (by dsimp [meas]; exact sort3_lt_of_lt_right (rank_lt_of_mem_dom u.2)))
      · refine ih (α, γ, u.1, ⟨0, by decide⟩) (Prod.Lex.left _ _ ?_)
        dsimp [meas]; rw [sort3_comm_23 (wRank α) (wRank u.1) (wRank γ)]
        exact sort3_lt_of_lt_middle (rank_lt_of_mem_dom u.2)
  exact ⟨le_iInf fun α ↦ le_iInf fun β ↦ le_iInf fun γ ↦ hmain (α, β, γ, ⟨0, by decide⟩),
    le_iInf fun α ↦ le_iInf fun β ↦ le_iInf fun γ ↦ hmain (α, β, γ, ⟨1, by decide⟩),
    le_iInf fun α ↦ le_iInf fun β ↦ le_iInf fun γ ↦ hmain (α, β, γ, ⟨2, by decide⟩)⟩

/-- **Lemma 4.1(4b)**: `s₁ ≤ ⋀_{α, β, γ ∈ W} (α =_W β × γ ∈_W α → γ ∈_W β)`. -/
theorem s1Comb_le (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    s1Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (memVal γ α)) (memVal γ β) := (s123Comb_le A κ).1

/-- **Lemma 4.1(5b)**: `s₂ ≤ ⋀_{α, β, γ ∈ W} (α =_W β × α ∈_W γ → β ∈_W γ)`. -/
theorem s2Comb_le (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    s2Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (memVal α γ)) (memVal β γ) := (s123Comb_le A κ).2.1

/-- **Lemma 4.1(6b)**: `s₃ ≤ ⋀_{α, β, γ ∈ W} (α =_W β × γ =_W α → γ =_W β)`. -/
theorem s3Comb_le (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u}) :
    s3Comb A ≤ ⨅ α : WSet A κ, ⨅ β : WSet A κ, ⨅ γ : WSet A κ,
      A.imp (A.prod (eqVal α β) (eqVal γ α)) (eqVal γ β) := (s123Comb_le A κ).2.2

end LemmaNot

/-! ### 4. Lemma 4.2: Substitution of Equals in Formulas -/

section LemmaSubfor

open ImplicativeAlgebra

/-- Context-wise implicative equality `α =_W β` on `n`-tuples `α, β : Fin n → WSet A κ`. -/
noncomputable def vecEqVal (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ}, (Fin n → WSet A κ) → (Fin n → WSet A κ) → A.carrier
  | 0, _, _ => ⊤
  | _ + 1, α, β =>
      A.prod (vecEqVal A (Fin.init α) (Fin.init β)) (eqVal (α (Fin.last _)) (β (Fin.last _)))

@[simp] lemma vecEqVal_zero (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}}
    (α β : Fin 0 → WSet A κ) : vecEqVal A α β = ⊤ := rfl
@[simp] lemma vecEqVal_succ (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} {n : ℕ}
    (α β : Fin (n + 1) → WSet A κ) :
    vecEqVal A α β =
      A.prod (vecEqVal A (Fin.init α) (Fin.init β)) (eqVal (α (Fin.last n)) (β (Fin.last n))) := rfl

/-- Pure projection term extracting the `i`-th equality `α i =_W β i` from `vecEqVal A α β`. -/
def vecProjTerm {α : Type u} : ∀ {n : ℕ}, Fin n → LTerm α
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.lastCases (.lam (.app LTerm.p2Lam (.var 0)))
      (fun j ↦ .lam (.app (vecProjTerm j) (.app LTerm.p1Lam (.var 0)))) i

theorem isPure_vecProjTerm {α : Type u} : ∀ {n : ℕ} (i : Fin n), (vecProjTerm (α := α) i).IsPure
  | 0, i => Fin.elim0 i
  | _ + 1, i => Fin.lastCases (by simp [vecProjTerm])
      (fun j ↦ by simp [vecProjTerm, isPure_vecProjTerm j]) i

theorem vecProjTerm_eval_le (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ} (i : Fin n) (env : ℕ → A.carrier) (α β : Fin n → WSet A κ),
      (vecProjTerm i).eval A env ≤ A.imp (vecEqVal A α β) (eqVal (α i) (β i))
  | 0, i, _, _, _ => Fin.elim0 i
  | _ + 1, i, env, α, β => by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [vecProjTerm, vecEqVal, Fin.lastCases_last]; exact lam_rule fun _ hx ↦ snd_rule hx
      · simp only [vecProjTerm, vecEqVal, Fin.lastCases_castSucc]
        exact lam_rule fun x hx ↦ app_rule
          (vecProjTerm_eval_le A j (fun n ↦ Nat.casesOn n x env) (Fin.init α) (Fin.init β))
          (fst_rule hx)

/-- Pure term realizing reflexivity `⊤ → vecEqVal A α α`. -/
def vecReflTerm {α : Type u} : ℕ → LTerm α
  | 0 => .lam (.var 0)
  | n + 1 => .lam (.app (.app LTerm.pLam (.app (vecReflTerm n) (.var 0))) rhoTerm)

theorem isPure_vecReflTerm {α : Type u} : ∀ n : ℕ, (vecReflTerm (α := α) n).IsPure
  | 0 => trivial
  | n + 1 => by simp [vecReflTerm, isPure_vecReflTerm n]

theorem vecReflTerm_eval_le (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ} (env : ℕ → A.carrier) (α : Fin n → WSet A κ),
      (vecReflTerm n).eval A env ≤ A.imp ⊤ (vecEqVal A α α)
  | 0, _, _ => lam_rule fun _ hx ↦ hx
  | _ + 1, _, α => lam_rule fun _ hx ↦
      pair_rule (app_rule (vecReflTerm_eval_le A _ (Fin.init α)) hx)
        ((rhoComb_le_eqVal A κ).trans (iInf_le _ _))

/-- Pure term realizing symmetry `vecEqVal A α β → vecEqVal A β α`. -/
def vecSymmTerm {α : Type u} : ℕ → LTerm α
  | 0 => .lam (.var 0)
  | n + 1 =>
      let sig : LTerm α :=
        .lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0))) (.app LTerm.p1Lam (.var 0)))
      .lam (.app (.app LTerm.pLam (.app (vecSymmTerm n) (.app LTerm.p1Lam (.var 0))))
        (.app sig (.app LTerm.p2Lam (.var 0))))

theorem isPure_vecSymmTerm {α : Type u} : ∀ n : ℕ, (vecSymmTerm (α := α) n).IsPure
  | 0 => trivial
  | n + 1 => by simp [vecSymmTerm, isPure_vecSymmTerm n]

theorem vecSymmTerm_eval_le (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ} (env : ℕ → A.carrier) (α β : Fin n → WSet A κ),
      (vecSymmTerm n).eval A env ≤ A.imp (vecEqVal A α β) (vecEqVal A β α)
  | 0, _, _, _ => lam_rule fun _ hx ↦ hx
  | n + 1, env, α, β => lam_rule fun x hx ↦ by
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.prod (vecEqVal A (Fin.init α) (Fin.init β))
            (eqVal (α (Fin.last n)) (β (Fin.last n))) := hx
      have h1 := app_rule (vecSymmTerm_eval_le A _ (Fin.init α) (Fin.init β)) (fst_rule hx')
      have h2 : (LTerm.app (.lam (.app (.app LTerm.pLam (.app LTerm.p2Lam (.var 0)))
          (.app LTerm.p1Lam (.var 0)))) (.app LTerm.p2Lam (.var 0))).eval A
          (fun m ↦ Nat.casesOn m x env) ≤ eqVal (β (Fin.last n)) (α (Fin.last n)) := by
        refine app_rule (lam_rule fun _ hy ↦ ?_) (snd_rule hx')
        rw [eqVal_eq] at hy ⊢; exact pair_rule (snd_rule hy) (fst_rule hy)
      exact pair_rule h1 h2

/-- **Lemma 4.2 (`\label{subfor}`)**: for every `IntFormula n`, there exists a term `r` with
parameters in `A.separator` realizing `α =_W β × ‖φ[x]‖(α) → ‖φ[x]‖(β)`. -/
theorem exists_subst_term_int (A : ImplicativeAlgebra.{u}) {κ : Cardinal.{u}} :
    ∀ {n : ℕ} (φ : IntFormula n),
      ∃ r : LTerm A.carrier, r.ParamsIn A.separator ∧
        ∀ (env : ℕ → A.carrier) (α β : Fin n → WSet A κ),
          r.eval A env ≤ A.imp (A.prod (vecEqVal A α β) (φ.eval A α)) (φ.eval A β)
  | _, .falsum | _, .top => ⟨.lam (.app LTerm.p2Lam (.var 0)), by simp,
      fun _ _ _ ↦ lam_rule fun _ hx ↦ snd_rule hx⟩
  | _, .equal i j => by
      let sig : LTerm A.carrier := .const (sigmaComb A)
      let s3 : LTerm A.carrier := .const (s3Comb A)
      let t1 : LTerm A.carrier := .app sig (.app s3 (.app (.app LTerm.pLam
        (.app (vecProjTerm i) (.app LTerm.p1Lam (.var 0))))
        (.app sig (.app LTerm.p2Lam (.var 0)))))
      let t2 : LTerm A.carrier := .app s3 (.app (.app LTerm.pLam
        (.app (vecProjTerm j) (.app LTerm.p1Lam (.var 0)))) t1)
      refine ⟨.lam t2, by simp [t2, t1, sig, s3, (isPure_vecProjTerm i).paramsIn,
        (isPure_vecProjTerm j).paramsIn, sigmaComb_mem_separator A, s3Comb_mem_separator A],
        fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      let env0 : ℕ → A.carrier := fun m ↦ Nat.casesOn m x env
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A env0 ≤
          A.prod (vecEqVal A α β) (eqVal (α i) (α j)) := hx
      have hi := app_rule (vecProjTerm_eval_le A i env0 α β) (fst_rule hx')
      have hj := app_rule (vecProjTerm_eval_le A j env0 α β) (fst_rule hx')
      have hsig0 := app_rule (t := sig)
        ((sigmaComb_le_eqVal_symm A κ).trans ((iInf_le _ (α i)).trans (iInf_le _ (α j))))
        (snd_rule hx')
      have hs3a := app_rule (t := s3) ((s3Comb_le A κ).trans
        ((iInf_le _ (α i)).trans ((iInf_le _ (β i)).trans (iInf_le _ (α j)))))
        (pair_rule hi hsig0)
      have hsig := app_rule (t := sig)
        ((sigmaComb_le_eqVal_symm A κ).trans ((iInf_le _ (α j)).trans (iInf_le _ (β i)))) hs3a
      exact app_rule (t := s3) ((s3Comb_le A κ).trans
        ((iInf_le _ (α j)).trans ((iInf_le _ (β j)).trans (iInf_le _ (β i)))))
        (pair_rule hj hsig)
  | _, .mem i j => by
      let s1 : LTerm A.carrier := .const (s1Comb A)
      let s2 : LTerm A.carrier := .const (s2Comb A)
      let t1 : LTerm A.carrier := .app s1 (.app (.app LTerm.pLam
        (.app (vecProjTerm j) (.app LTerm.p1Lam (.var 0)))) (.app LTerm.p2Lam (.var 0)))
      let t2 : LTerm A.carrier := .app s2 (.app (.app LTerm.pLam
        (.app (vecProjTerm i) (.app LTerm.p1Lam (.var 0)))) t1)
      refine ⟨.lam t2, by simp [t2, t1, s1, s2, (isPure_vecProjTerm i).paramsIn,
        (isPure_vecProjTerm j).paramsIn, s1Comb_mem_separator A, s2Comb_mem_separator A],
        fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      let env0 : ℕ → A.carrier := fun m ↦ Nat.casesOn m x env
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A env0 ≤
          A.prod (vecEqVal A α β) (memVal (α i) (α j)) := hx
      have hi := app_rule (vecProjTerm_eval_le A i env0 α β) (fst_rule hx')
      have hj := app_rule (vecProjTerm_eval_le A j env0 α β) (fst_rule hx')
      have hs1 := app_rule (t := s1) ((s1Comb_le A κ).trans
        ((iInf_le _ (α j)).trans ((iInf_le _ (β j)).trans (iInf_le _ (α i)))))
        (pair_rule hj (snd_rule hx'))
      exact app_rule (t := s2) ((s2Comb_le A κ).trans
        ((iInf_le _ (α i)).trans ((iInf_le _ (β i)).trans (iInf_le _ (β j)))))
        (pair_rule hi hs1)
  | _, .and φ ψ => by
      obtain ⟨rφ, hpφ, hφ⟩ := exists_subst_term_int A φ
      obtain ⟨rψ, hpψ, hψ⟩ := exists_subst_term_int A ψ
      let t : LTerm A.carrier := .lam (.app (.app LTerm.pLam
        (.app (rφ.shift 0) (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0)))
          (.app LTerm.p1Lam (.app LTerm.p2Lam (.var 0))))))
        (.app (rψ.shift 0) (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0)))
          (.app LTerm.p2Lam (.app LTerm.p2Lam (.var 0))))))
      refine ⟨t, by simp [t, hpφ, hpψ], fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      rw [IntFormula.eval_and] at hx ⊢
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.prod (vecEqVal A α β) (A.prod (φ.eval A α) (ψ.eval A α)) := hx
      have h1 : (rφ.shift 0).eval A (fun n ↦ Nat.casesOn n x env) ≤
          A.imp (A.prod (vecEqVal A α β) (φ.eval A α)) (φ.eval A β) := by
        rw [LTerm.eval_shift]; exact hφ env α β
      have h2 : (rψ.shift 0).eval A (fun n ↦ Nat.casesOn n x env) ≤
          A.imp (A.prod (vecEqVal A α β) (ψ.eval A α)) (ψ.eval A β) := by
        rw [LTerm.eval_shift]; exact hψ env α β
      exact pair_rule (app_rule h1 (pair_rule (fst_rule hx') (fst_rule (snd_rule hx'))))
        (app_rule h2 (pair_rule (fst_rule hx') (snd_rule (snd_rule hx'))))
  | _, .or φ ψ => by
      obtain ⟨rφ, hpφ, hφ⟩ := exists_subst_term_int A φ
      obtain ⟨rψ, hpψ, hψ⟩ := exists_subst_term_int A ψ
      let b1 : LTerm A.carrier := .lam (.app LTerm.j1Lam
        (.app ((rφ.shift 0).shift 0)
          (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) (.var 0))))
      let b2 : LTerm A.carrier := .lam (.app LTerm.j2Lam
        (.app ((rψ.shift 0).shift 0)
          (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) (.var 0))))
      let t : LTerm A.carrier :=
        .lam (.app (.app (.app LTerm.eLam (.app LTerm.p2Lam (.var 0))) b1) b2)
      refine ⟨t, by simp [t, b1, b2, hpφ, hpψ], fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      rw [IntFormula.eval_or] at hx ⊢
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.prod (vecEqVal A α β) (A.sum (φ.eval A α) (ψ.eval A α)) := hx
      refine sumElim_rule (snd_rule hx') (lam_rule fun a ha ↦ ?_) (lam_rule fun b hb ↦ ?_)
      · have h1 : ((rφ.shift 0).shift 0).eval A
            (fun m ↦ Nat.casesOn m a (fun k ↦ Nat.casesOn k x env)) ≤
            A.imp (A.prod (vecEqVal A α β) (IntFormula.eval A φ α)) (IntFormula.eval A φ β) := by
          rw [LTerm.eval_shift, LTerm.eval_shift]; exact hφ env α β
        exact inl_rule (app_rule h1 (pair_rule (fst_rule hx') ha))
      · have h2 : ((rψ.shift 0).shift 0).eval A
            (fun m ↦ Nat.casesOn m b (fun k ↦ Nat.casesOn k x env)) ≤
            A.imp (A.prod (vecEqVal A α β) (IntFormula.eval A ψ α)) (IntFormula.eval A ψ β) := by
          rw [LTerm.eval_shift, LTerm.eval_shift]; exact hψ env α β
        exact inr_rule (app_rule h2 (pair_rule (fst_rule hx') hb))
  | n, .imp φ ψ => by
      obtain ⟨rφ, hpφ, hφ⟩ := exists_subst_term_int A φ
      obtain ⟨rψ, hpψ, hψ⟩ := exists_subst_term_int A ψ
      let sym := vecSymmTerm (α := A.carrier) n
      let aφ : LTerm A.carrier := .app ((rφ.shift 0).shift 0)
        (.app (.app LTerm.pLam (.app sym (.app LTerm.p1Lam (.var 1)))) (.var 0))
      let aψ : LTerm A.carrier := .app ((rψ.shift 0).shift 0)
        (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) (.app (.app LTerm.p2Lam (.var 1)) aφ))
      refine ⟨.lam (.lam aψ), by simp [aψ, aφ, sym, hpψ, (isPure_vecSymmTerm n).paramsIn, hpφ],
        fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      rw [IntFormula.eval_imp] at hx ⊢; refine lam_rule fun y hy ↦ ?_
      let env' : ℕ → A.carrier := fun m ↦ Nat.casesOn m y (fun k ↦ Nat.casesOn k x env)
      have hx' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤
          A.prod (vecEqVal A α β) (A.imp (φ.eval A α) (ψ.eval A α)) := hx
      have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤ φ.eval A β := hy
      have h1 : ((rφ.shift 0).shift 0).eval A env' ≤
          A.imp (A.prod (vecEqVal A β α) (φ.eval A β)) (φ.eval A α) := by
        rw [LTerm.eval_shift, LTerm.eval_shift]; exact hφ env β α
      have h2 : ((rψ.shift 0).shift 0).eval A env' ≤
          A.imp (A.prod (vecEqVal A α β) (ψ.eval A α)) (ψ.eval A β) := by
        rw [LTerm.eval_shift, LTerm.eval_shift]; exact hψ env α β
      have hφa := app_rule h1
        (pair_rule (app_rule (vecSymmTerm_eval_le A _ α β) (fst_rule hx')) hy')
      exact app_rule h2 (pair_rule (fst_rule hx') (app_rule (snd_rule hx') hφa))
  | _, .all φ => by
      obtain ⟨rφ, hpφ, hφ⟩ := exists_subst_term_int A φ
      let t : LTerm A.carrier := .lam (.app (rφ.shift 0)
        (.app (.app LTerm.pLam (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0))) rhoTerm))
          (.app LTerm.p2Lam (.var 0))))
      refine ⟨t, by simp [t, hpφ, isPure_rhoTerm.paramsIn], fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      rw [IntFormula.eval_all] at hx ⊢; refine forallIntro_rule fun γ ↦ ?_
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.prod (vecEqVal A α β) (A.iForall fun δ ↦ IntFormula.eval A φ (Fin.snoc α δ)) := hx
      have h1 : (rφ.shift 0).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.imp (A.prod (vecEqVal A (Fin.snoc α γ) (Fin.snoc β γ))
            (IntFormula.eval A φ (Fin.snoc α γ))) (IntFormula.eval A φ (Fin.snoc β γ)) := by
        rw [LTerm.eval_shift]; exact hφ env (Fin.snoc α γ) (Fin.snoc β γ)
      have hvec : (LTerm.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 0))) rhoTerm).eval A
          (fun m ↦ Nat.casesOn m x env) ≤ vecEqVal A (Fin.snoc α γ) (Fin.snoc β γ) := by
        simp only [vecEqVal, Fin.init_snoc, Fin.snoc_last]
        exact pair_rule (fst_rule hx') ((rhoComb_le_eqVal A κ).trans (iInf_le _ γ))
      exact app_rule h1 (pair_rule hvec (forallElim_rule (snd_rule hx') γ))
  | _, .ex φ => by
      obtain ⟨rφ, hpφ, hφ⟩ := exists_subst_term_int A φ
      let inner : LTerm A.carrier := .app ((rφ.shift 0).shift 0)
        (.app (.app LTerm.pLam (.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) rhoTerm))
          (.var 0))
      let t : LTerm A.carrier :=
        .lam (.app (.app LTerm.p2Lam (.var 0)) (.lam (.lam (.app (.var 0) (inner.shift 0)))))
      have hpr3 : (((rφ.shift 0).shift 0).shift 0).ParamsIn A.separator :=
        ((hpφ.shift 0).shift 0).shift 0
      refine ⟨t, by simp [t, inner, hpr3, isPure_rhoTerm.paramsIn],
        fun env α β ↦ lam_rule fun x hx ↦ ?_⟩
      rw [IntFormula.eval_ex] at hx ⊢
      have hx' : (LTerm.var 0 : LTerm A.carrier).eval A (fun m ↦ Nat.casesOn m x env) ≤
          A.prod (vecEqVal A α β) (A.iExists fun δ ↦ IntFormula.eval A φ (Fin.snoc α δ)) := hx
      refine existsElim_rule (snd_rule hx') fun γ y hy ↦ ?_
      let env' : ℕ → A.carrier := fun m ↦ Nat.casesOn m y (fun k ↦ Nat.casesOn k x env)
      have hx'' : (LTerm.var 1 : LTerm A.carrier).eval A env' ≤
          A.prod (vecEqVal A α β) (A.iExists fun δ ↦ IntFormula.eval A φ (Fin.snoc α δ)) := hx
      have hy' : (LTerm.var 0 : LTerm A.carrier).eval A env' ≤
          IntFormula.eval A φ (Fin.snoc α γ) := hy
      have h1 : ((rφ.shift 0).shift 0).eval A env' ≤
          A.imp (A.prod (vecEqVal A (Fin.snoc α γ) (Fin.snoc β γ))
            (IntFormula.eval A φ (Fin.snoc α γ))) (IntFormula.eval A φ (Fin.snoc β γ)) := by
        rw [LTerm.eval_shift, LTerm.eval_shift]; exact hφ env (Fin.snoc α γ) (Fin.snoc β γ)
      have hvec : (LTerm.app (.app LTerm.pLam (.app LTerm.p1Lam (.var 1))) rhoTerm).eval A
          env' ≤ vecEqVal A (Fin.snoc α γ) (Fin.snoc β γ) := by
        simp only [vecEqVal, Fin.init_snoc, Fin.snoc_last]
        exact pair_rule (fst_rule hx'') ((rhoComb_le_eqVal A κ).trans (iInf_le _ γ))
      exact existsIntro_rule (f := fun δ ↦ IntFormula.eval A φ (Fin.snoc β δ)) γ
        (app_rule h1 (pair_rule hvec hy'))

/-- **Lemma 4.2 (`\label{subfor}`)**: existence of `r^{φ[x]} ∈ Σ` realizing substitution of equals
in `φ`. -/
theorem exists_subst_realizer_int (A : ImplicativeAlgebra.{u}) (κ : Cardinal.{u})
    {n : ℕ} (φ : IntFormula n) :
    ∃ r ∈ A.separator,
      r ≤ ⨅ α : Fin n → WSet A κ, ⨅ β : Fin n → WSet A κ,
        A.imp (A.prod (vecEqVal A α β) (φ.eval A α)) (φ.eval A β) := by
  obtain ⟨t, ht, hle⟩ := exists_subst_term_int (κ := κ) A φ
  exact ⟨t.eval A (fun _ ↦ A.iComb), LTerm.eval_mem_separator ht fun _ ↦ A.iComb_mem_separator,
    le_iInf fun α ↦ le_iInf fun β ↦ hle _ α β⟩

end LemmaSubfor

end Papers.arxiv_2301_11740
