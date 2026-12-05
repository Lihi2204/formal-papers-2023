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

public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Syntax, Axioms, and Schemata of Intuitionistic Set Theory ($\mathbf{IZF}$)

This module formalizes Section 2 and the classical $\mathbf{ZF}$ axiom schemata from Section 5
of Samuele Maschio, *Implicative models of intuitionistic set theory* (`arXiv:2301.11740v1`),
built directly on the canonical relational first-order language `FirstOrder.Language.setTheory`
($\mathcal{L}_\in$).

## Main declarations

- **Atomic formulas and bound-variable substitution**: `bvar`, `memFormula`, `eqFormula`,
  `substAllBoundVars`, `mapBoundVars`, `substBoundVar`, `instantiateLast`.
- **Bounded-quantifier and set-theoretic shorthands**: `allMem` ($\forall x \in y\,\varphi$),
  `exMem` ($\exists x \in y\,\varphi$), `subsetFormula` ($x \subseteq y$),
  `emptyFormula` ($\forall y \in x\,\bot$), and `allsFormula` (universal closure).
- **Axioms and schemata of $\mathbf{IZF}$ and classical $\mathbf{ZF}$**: `empSentence`,
  `extSentence`, `pairSentence`, `unionSentence`, `powSentence`, `inf1Formula`, `inf2Formula`,
  `infSentence`, `sepSentence`, `colSentence`, `memIndSentence`, `IZFAxiom`,
  `IZFAxiom.toSentence`, `izfTheory`, and `dneSentence`.

## Source correspondence

- Section 2 (`IMPLICATIVESETMODELversionesemplificata.tex`, lines 33–48):
  - Line 35: `allMem`, `exMem`, `subsetFormula`, `emptyFormula`, `allsFormula`.
  - Line 39 ($\mathbf{Emp}$): `empSentence`.
  - Line 40 ($\mathbf{Ext}$): `extSentence`.
  - Line 41 ($\mathbf{Pair}$): `pairSentence`.
  - Line 42 ($\mathbf{Union}$): `unionSentence`.
  - Line 43 ($\mathbf{Pow}$): `powSentence`.
  - Line 44 ($\mathbf{Inf}$): `inf1Formula`, `inf2Formula`, `infSentence`.
  - Line 45 ($\mathbf{Sep}_\varphi$): `sepSentence`.
  - Line 46 ($\mathbf{Col}$): `colSentence`.
  - Line 47 ($\mathbf{\in\textrm{-}Ind}_\varphi$): `memIndSentence`.
- Section 5 (`IMPLICATIVESETMODELversionesemplificata.tex`, line 438):
  - `dneSentence`.
-/

@[expose] public section

namespace Papers.arxiv_2301_11740

open FirstOrder FirstOrder.Language

/-! ### Atomic terms, formulas, variable substitution, and shorthands -/

/-- The bound variable indexed by `i : Fin n` as a term in `FirstOrder.Language.setTheory`. -/
def bvar {n : ℕ} (i : Fin n) :
    FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Unfolding equation for `bvar`. -/
theorem bvar_def {n : ℕ} (i : Fin n) :
    bvar i = (Term.var (Sum.inr i) : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :=
  rfl

@[simp]
theorem realize_bvar {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (i : Fin n) :
    (bvar i).realize (Sum.elim v xs) = xs i :=
  rfl

/-- The atomic membership formula $t_1 \in t_2$ in `FirstOrder.Language.setTheory`. -/
def memFormula {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  FirstOrder.Language.setTheory.memSymb.boundedFormula₂ t₁ t₂

/-- Unfolding equation for `memFormula`. -/
theorem memFormula_def {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    memFormula t₁ t₂ = FirstOrder.Language.setTheory.memSymb.boundedFormula₂ t₁ t₂ :=
  rfl

@[simp]
theorem realize_memFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M)
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    (memFormula t₁ t₂).Realize v xs ↔
      Structure.RelMap FirstOrder.Language.setTheory.memSymb
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel₂

/-- The atomic equality formula $t_1 = t_2$ in `FirstOrder.Language.setTheory`. -/
def eqFormula {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  t₁.bdEqual t₂

/-- Unfolding equation for `eqFormula`. -/
theorem eqFormula_def {n : ℕ}
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    eqFormula t₁ t₂ = t₁.bdEqual t₂ :=
  rfl

@[simp]
theorem realize_eqFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M)
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n)) :
    (eqFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) :=
  Iff.rfl

/-- Simultaneous capture-avoiding substitution of terms `σ : Fin m → Term (Empty ⊕ Fin k)` for
all in-scope bound variables of a `FirstOrder.Language.setTheory` bounded formula. -/
def substAllBoundVars : ∀ {m k : ℕ}
    (_σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k)),
    FirstOrder.Language.setTheory.BoundedFormula Empty m →
    FirstOrder.Language.setTheory.BoundedFormula Empty k
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, _, σ, .rel R ts =>
      .rel R fun j ↦ (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | _, _, σ, .imp φ₁ φ₂ =>
      (substAllBoundVars σ φ₁).imp (substAllBoundVars σ φ₂)
  | _, k, σ, .all φ =>
      let σ' : Fin (_ + 1) → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin (k + 1)) :=
        Fin.lastCases (bvar (Fin.last k)) fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc)
      (substAllBoundVars σ' φ).all

@[simp]
theorem substAllBoundVars_falsum {m k : ℕ}
    (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k)) :
    substAllBoundVars σ (.falsum : FirstOrder.Language.setTheory.BoundedFormula Empty m) =
      .falsum :=
  rfl

@[simp]
theorem substAllBoundVars_equal {m k : ℕ}
    (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (t₁ t₂ : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin m)) :
    substAllBoundVars σ (.equal t₁ t₂) =
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) :=
  rfl

@[simp]
theorem substAllBoundVars_rel {m k l : ℕ}
    (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (R : FirstOrder.Language.setTheory.Relations l)
    (ts : Fin l → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin m)) :
    substAllBoundVars σ (.rel R ts) =
      .rel R (fun j ↦ (ts j).subst (Sum.elim (Term.var ∘ Sum.inl) σ)) :=
  rfl

@[simp]
theorem substAllBoundVars_imp {m k : ℕ}
    (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (φ₁ φ₂ : FirstOrder.Language.setTheory.BoundedFormula Empty m) :
    substAllBoundVars σ (φ₁.imp φ₂) =
      (substAllBoundVars σ φ₁).imp (substAllBoundVars σ φ₂) :=
  rfl

@[simp]
theorem substAllBoundVars_all {m k : ℕ}
    (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (m + 1)) :
    substAllBoundVars σ φ.all =
      (substAllBoundVars
        (Fin.lastCases (bvar (Fin.last k)) fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        φ).all :=
  rfl

private theorem realize_substAllBoundVars_term {M : Type*}
    [FirstOrder.Language.setTheory.Structure M]
    {m k : ℕ} (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin m))
    (v : Empty → M) (xs : Fin k → M) :
    (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)).realize (Sum.elim v xs) =
      t.realize (Sum.elim v fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  rw [Term.realize_subst]
  congr 1
  ext x
  rcases x with e | i
  · exact isEmptyElim e
  · rfl

@[simp]
theorem realize_substAllBoundVars {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {m k : ℕ} (σ : Fin m → FirstOrder.Language.setTheory.Term (Empty ⊕ Fin k))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty m)
    (v : Empty → M) (xs : Fin k → M) :
    (substAllBoundVars σ φ).Realize v xs ↔
      φ.Realize v fun i ↦ (σ i).realize (Sum.elim v xs) := by
  induction φ generalizing k with
  | falsum => rfl
  | equal t₁ t₂ =>
      simp only [substAllBoundVars, BoundedFormula.Realize, realize_substAllBoundVars_term]
  | rel R ts =>
      simp only [substAllBoundVars, BoundedFormula.Realize, realize_substAllBoundVars_term]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [substAllBoundVars, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
      simp only [substAllBoundVars, BoundedFormula.Realize]
      refine forall_congr' fun a ↦ (ih _ _).trans (iff_of_eq (congrArg (φ.Realize v) ?_))
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · simp [Term.realize_relabel, Sum.elim_comp_map]

/-- Reindexes bound variables of a bounded formula along `f : Fin m → Fin k`. -/
def mapBoundVars {m k : ℕ} (f : Fin m → Fin k)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty m) :
    FirstOrder.Language.setTheory.BoundedFormula Empty k :=
  substAllBoundVars (fun i ↦ bvar (f i)) φ

@[simp]
theorem realize_mapBoundVars {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {m k : ℕ} (f : Fin m → Fin k)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty m)
    (v : Empty → M) (xs : Fin k → M) :
    (mapBoundVars f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) :=
  realize_substAllBoundVars _ φ v xs

/-- Capture-avoiding substitution of a term `t` for a single bound variable `i : Fin n`. -/
def substBoundVar {n : ℕ} (i : Fin n)
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  substAllBoundVars (fun j ↦ if j = i then t else bvar j) φ

@[simp]
theorem realize_substBoundVar {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (i : Fin n) (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n)
    (v : Empty → M) (xs : Fin n → M) :
    (substBoundVar i t φ).Realize v xs ↔
      φ.Realize v (Function.update xs i (t.realize (Sum.elim v xs))) := by
  rw [substBoundVar, realize_substAllBoundVars]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Instantiates the outermost bound variable `Fin.last n` of `φ : BoundedFormula Empty (n + 1)`
with a term `t : Term (Empty ⊕ Fin n)`, yielding a `BoundedFormula Empty n`. -/
def instantiateLast {n : ℕ}
    (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  substAllBoundVars (Fin.lastCases t bvar) φ

@[simp]
theorem realize_instantiateLast {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (t : FirstOrder.Language.setTheory.Term (Empty ⊕ Fin n))
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1))
    (v : Empty → M) (xs : Fin n → M) :
    (instantiateLast t φ).Realize v xs ↔
      φ.Realize v (Fin.snoc xs (t.realize (Sum.elim v xs))) := by
  rw [instantiateLast, realize_substAllBoundVars]
  refine iff_of_eq (congrArg (φ.Realize v) ?_)
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Bounded universal quantification $\forall x \in y\,\varphi$, defined as
$\forall x\,(x \in y \to \varphi)$ where `x` is the newly bound variable `Fin.last n`. -/
def allMem {n : ℕ} (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  ((memFormula (bvar (Fin.last n)) (bvar y.castSucc)).imp φ).all

/-- Unfolding equation for `allMem`. -/
theorem allMem_def {n : ℕ} (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    allMem y φ = ((memFormula (bvar (Fin.last n)) (bvar y.castSucc)).imp φ).all :=
  rfl

@[simp]
theorem realize_allMem {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    (allMem y φ).Realize v xs ↔
      ∀ a : M,
        Structure.RelMap FirstOrder.Language.setTheory.memSymb ![a, xs y] →
          φ.Realize v (Fin.snoc xs a) := by
  simp [allMem]

/-- Bounded existential quantification $\exists x \in y\,\varphi$, defined as
$\exists x\,(x \in y \wedge \varphi)$ where `x` is the newly bound variable `Fin.last n`. -/
def exMem {n : ℕ} (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  ((memFormula (bvar (Fin.last n)) (bvar y.castSucc)) ⊓ φ).ex

/-- Unfolding equation for `exMem`. -/
theorem exMem_def {n : ℕ} (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    exMem y φ = ((memFormula (bvar (Fin.last n)) (bvar y.castSucc)) ⊓ φ).ex :=
  rfl

@[simp]
theorem realize_exMem {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (y : Fin n)
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    (exMem y φ).Realize v xs ↔
      ∃ a : M,
        Structure.RelMap FirstOrder.Language.setTheory.memSymb ![a, xs y] ∧
          φ.Realize v (Fin.snoc xs a) := by
  simp [exMem]

/-- The subset shorthand $x \subseteq y :\equiv \forall z \in x\,(z \in y)$. -/
def subsetFormula {n : ℕ} (x y : Fin n) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  allMem x (memFormula (bvar (Fin.last n)) (bvar y.castSucc))

/-- Unfolding equation for `subsetFormula`. -/
theorem subsetFormula_def {n : ℕ} (x y : Fin n) :
    subsetFormula x y = allMem x (memFormula (bvar (Fin.last n)) (bvar y.castSucc)) :=
  rfl

@[simp]
theorem realize_subsetFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (x y : Fin n) :
    (subsetFormula x y).Realize v xs ↔
      ∀ z : M,
        Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, xs x] →
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, xs y] := by
  simp [subsetFormula]

/-- The emptiness shorthand $\forall y \in x\,\bot$. -/
def emptyFormula {n : ℕ} (x : Fin n) :
    FirstOrder.Language.setTheory.BoundedFormula Empty n :=
  allMem x ⊥

/-- Unfolding equation for `emptyFormula`. -/
theorem emptyFormula_def {n : ℕ} (x : Fin n) :
    emptyFormula x = allMem x ⊥ :=
  rfl

@[simp]
theorem realize_emptyFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (x : Fin n) :
    (emptyFormula x).Realize v xs ↔
      ∀ y : M, ¬ Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, xs x] := by
  simp [emptyFormula]

/-- Universal closure of a bounded formula with `n` in-scope bound variables. -/
def allsFormula {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    FirstOrder.Language.setTheory.Sentence :=
  φ.alls

/-- Unfolding equation for `allsFormula`. -/
theorem allsFormula_def {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    allsFormula φ = φ.alls :=
  rfl

@[simp]
theorem realize_allsFormula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    (allsFormula φ).Realize M ↔ ∀ xs : Fin n → M, φ.Realize Empty.elim xs := by
  induction n with
  | zero =>
      simp only [allsFormula, BoundedFormula.alls, Sentence.Realize, Formula.Realize]
      have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ isEmptyElim e
      rw [hv]
      exact ⟨fun h xs ↦ Subsingleton.elim xs default ▸ h, fun h ↦ h default⟩
  | succ n ih =>
      simp only [allsFormula, BoundedFormula.alls] at ih ⊢
      rw [ih]
      constructor
      · intro h xs
        rw [← Fin.snoc_init_self xs]
        exact h (Fin.init xs) (xs (Fin.last n))
      · intro h ys a
        exact h (Fin.snoc ys a)

/-! ### Axioms and schemata of $\mathbf{IZF}$ and classical $\mathbf{ZF}$ -/

/-- $\mathbf{Emp}$: $\exists x \forall y \in x\,\bot$. -/
def empSentence : FirstOrder.Language.setTheory.Sentence :=
  (emptyFormula (0 : Fin 1)).ex

@[simp]
theorem realize_empSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    empSentence.Realize M ↔
      ∃ x : M, ∀ y : M, ¬ Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, x] := by
  simp only [empSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    realize_emptyFormula]
  rw [Subsingleton.elim (default : Fin 0 → M) (![] : Fin 0 → M)]
  simp [Fin.snoc_zero]

/-- $\mathbf{Ext}$: $\forall x \forall y\,(x \subseteq y \wedge y \subseteq x \to x = y)$. -/
def extSentence : FirstOrder.Language.setTheory.Sentence :=
  allsFormula
    (((subsetFormula (0 : Fin 2) 1) ⊓ (subsetFormula 1 0)).imp
      (eqFormula (bvar (0 : Fin 2)) (bvar 1)))

@[simp]
theorem realize_extSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    extSentence.Realize M ↔
      ∀ x y : M,
        (∀ z : M,
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y]) →
        (∀ z : M,
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y] →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x]) →
        x = y := by
  simp only [extSentence, realize_allsFormula, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_subsetFormula, realize_eqFormula, realize_bvar, and_imp]
  exact ⟨fun h x y ↦ h ![x, y], fun h xs ↦ h (xs 0) (xs 1)⟩

/-- $\mathbf{Pair}$: $\forall x \forall y \exists z\,(x \in z \wedge y \in z)$. -/
def pairSentence : FirstOrder.Language.setTheory.Sentence :=
  allsFormula
    (((memFormula (bvar (0 : Fin 3)) (bvar 2)) ⊓ (memFormula (bvar 1) (bvar 2))).ex)

@[simp]
theorem realize_pairSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    pairSentence.Realize M ↔
      ∀ x y : M, ∃ z : M,
        Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, z] ∧
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, z] := by
  simp only [pairSentence, realize_allsFormula, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_memFormula, realize_bvar]
  exact ⟨fun h x y ↦ h ![x, y], fun h xs ↦ h (xs 0) (xs 1)⟩

/-- $\mathbf{Union}$: $\forall x \exists u \forall y \in x \forall z \in y\,(z \in u)$. -/
def unionSentence : FirstOrder.Language.setTheory.Sentence :=
  allsFormula
    (allMem (0 : Fin 2)
      (allMem (2 : Fin 3) (memFormula (bvar (3 : Fin 4)) (bvar 1)))).ex

@[simp]
theorem realize_unionSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    unionSentence.Realize M ↔
      ∀ x : M, ∃ u : M,
        ∀ y : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, x] →
          ∀ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y] →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, u] := by
  simp only [unionSentence, realize_allsFormula, BoundedFormula.realize_ex, realize_allMem,
    realize_memFormula, realize_bvar]
  exact ⟨fun h x ↦ h ![x], fun h xs ↦ h (xs 0)⟩

/-- $\mathbf{Pow}$: $\forall x \exists z \forall y\,(y \subseteq x \to y \in z)$. -/
def powSentence : FirstOrder.Language.setTheory.Sentence :=
  allsFormula
    (((subsetFormula (2 : Fin 3) 0).imp (memFormula (bvar (2 : Fin 3)) (bvar 1))).all).ex

@[simp]
theorem realize_powSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    powSentence.Realize M ↔
      ∀ x : M, ∃ z : M, ∀ y : M,
        (∀ w : M,
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![w, y] →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![w, x]) →
        Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, z] := by
  simp only [powSentence, realize_allsFormula, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_subsetFormula,
    realize_memFormula, realize_bvar]
  exact ⟨fun h x ↦ h ![x], fun h xs ↦ h (xs 0)⟩

/-- First conjunct $\mathbf{Inf}_1(u) :\equiv \exists x \in u \forall y \in x\,\bot$ of Infinity. -/
def inf1Formula : FirstOrder.Language.setTheory.BoundedFormula Empty 1 :=
  exMem (0 : Fin 1) (emptyFormula (1 : Fin 2))

@[simp]
theorem realize_inf1Formula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    (v : Empty → M) (xs : Fin 1 → M) :
    inf1Formula.Realize v xs ↔
      ∃ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, xs 0] ∧
        ∀ y : M, ¬ Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, x] := by
  have h1 (a : M) : Fin.snoc (α := fun _ ↦ M) xs a 1 = a := rfl
  simp only [inf1Formula, realize_exMem, realize_emptyFormula, h1]

/-- Second conjunct
$\mathbf{Inf}_2(u) :\equiv \forall x \in u \exists y \in u\,(x \subseteq y \wedge x \in y \wedge
\forall z \in y\,(z \in x \vee z = x))$ of Infinity. -/
def inf2Formula : FirstOrder.Language.setTheory.BoundedFormula Empty 1 :=
  allMem (0 : Fin 1)
    (exMem (0 : Fin 2)
      ((subsetFormula (1 : Fin 3) 2) ⊓
        (memFormula (bvar (1 : Fin 3)) (bvar 2)) ⊓
        allMem (2 : Fin 3)
          ((memFormula (bvar (3 : Fin 4)) (bvar 1)) ⊔
            (eqFormula (bvar (3 : Fin 4)) (bvar 1)))))

@[simp]
theorem realize_inf2Formula {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    (v : Empty → M) (xs : Fin 1 → M) :
    inf2Formula.Realize v xs ↔
      ∀ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, xs 0] →
        ∃ y : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, xs 0] ∧
          ((∀ z : M,
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] →
              Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y]) ∧
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, y]) ∧
          ∀ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y] →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] ∨ z = x := by
  have h02 (a : M) : Fin.snoc (α := fun _ ↦ M) xs a 0 = xs 0 := rfl
  have h13 (a b : M) : Fin.snoc (α := fun _ ↦ M) (Fin.snoc xs a) b 1 = a := rfl
  have h23 (a b : M) : Fin.snoc (α := fun _ ↦ M) (Fin.snoc xs a) b 2 = b := rfl
  have h34 (a b c : M) :
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (Fin.snoc xs a) b) c 3 = c := rfl
  have h14 (a b c : M) :
      Fin.snoc (α := fun _ ↦ M) (Fin.snoc (Fin.snoc xs a) b) c 1 = a := rfl
  simp only [inf2Formula, realize_allMem, realize_exMem, realize_subsetFormula, realize_memFormula,
    realize_eqFormula, realize_bvar, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    h02, h13, h23, h34, h14]

/-- $\mathbf{Inf}$: $\exists u\,(\mathbf{Inf}_1(u) \wedge \mathbf{Inf}_2(u))$. -/
def infSentence : FirstOrder.Language.setTheory.Sentence :=
  (inf1Formula ⊓ inf2Formula).ex

@[simp]
theorem realize_infSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M] :
    infSentence.Realize M ↔
      ∃ u : M,
        (∃ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, u] ∧
          ∀ y : M, ¬ Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, x]) ∧
        (∀ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, u] →
          ∃ y : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, u] ∧
            ((∀ z : M,
              Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] →
                Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y]) ∧
              Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, y]) ∧
            ∀ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y] →
              Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] ∨ z = x) := by
  simp only [infSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_inf1Formula, realize_inf2Formula, Fin.snoc_zero]

/-- $\mathbf{Sep}_\varphi$:
$\forall w_1 \dots \forall w_n \forall x \exists y\,(\forall z \in y\,(z \in x \wedge \varphi)
\wedge \forall z \in x\,(\varphi \to z \in y))$
for a formula in context $\varphi[w_1, \dots, w_n, x, z]$. -/
def sepSentence {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 2)) :
    FirstOrder.Language.setTheory.Sentence :=
  let lhs := allMem (Fin.last (n + 1))
    ((memFormula (bvar (Fin.last (n + 2))) (bvar (Fin.last n).castSucc.castSucc)) ⊓
      φ.liftAt 1 (n + 1))
  let rhs := allMem (Fin.last n).castSucc
    ((φ.liftAt 1 (n + 1)).imp
      (memFormula (bvar (Fin.last (n + 2))) (bvar (Fin.last (n + 1)).castSucc)))
  allsFormula (n := n + 1) (lhs ⊓ rhs).ex

/-- Unfolding equation for `sepSentence`. -/
theorem sepSentence_def {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 2)) :
    sepSentence φ =
      allsFormula (n := n + 1)
        ((allMem (Fin.last (n + 1))
            ((memFormula (bvar (Fin.last (n + 2))) (bvar (Fin.last n).castSucc.castSucc)) ⊓
              φ.liftAt 1 (n + 1))) ⊓
          (allMem (Fin.last n).castSucc
            ((φ.liftAt 1 (n + 1)).imp
              (memFormula (bvar (Fin.last (n + 2))) (bvar (Fin.last (n + 1)).castSucc))))).ex :=
  rfl

@[simp]
theorem realize_sepSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 2)) :
    (sepSentence φ).Realize M ↔
      ∀ (w : Fin n → M) (x : M), ∃ y : M,
        (∀ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y] →
          Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc w x) z)) ∧
        (∀ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, x] →
          φ.Realize Empty.elim (Fin.snoc (Fin.snoc w x) z) →
            Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, y]) := by
  have hlift : ∀ (w : Fin n → M) (x y z : M),
      (φ.liftAt 1 (n + 1)).Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc w x) y) z) ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc w x) z) := by
    intro w x y z
    rw [BoundedFormula.realize_liftAt_one (Nat.le_succ (n + 1))]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Nat.lt_succ_iff.mp j.isLt]
  simp only [sepSentence, realize_allsFormula, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_allMem, realize_memFormula, BoundedFormula.realize_imp,
    realize_bvar, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun h w x ↦ ?_, fun h xs ↦ ?_⟩
  · simpa only [hlift, Fin.snoc_last] using h (Fin.snoc w x)
  · rw [← Fin.snoc_init_self xs]
    simpa only [hlift, Fin.snoc_last] using h (Fin.init xs) (xs (Fin.last n))

/-- Variable-reindexing map for the antecedent of $\mathbf{Col}_\varphi$. -/
def colAntMap (n : ℕ) (i : Fin (n + 3)) : Fin (n + 3) :=
  if h : i.1 < n then ⟨i.1, by omega⟩
  else if i.1 = n then (Fin.last (n + 1)).castSucc
  else if i.1 = n + 1 then (Fin.last n).castSucc.castSucc
  else Fin.last (n + 2)

/-- Unfolding equation for `colAntMap`. -/
theorem colAntMap_apply (n : ℕ) (i : Fin (n + 3)) :
    colAntMap n i =
      if h : i.1 < n then ⟨i.1, by omega⟩
      else if i.1 = n then (Fin.last (n + 1)).castSucc
      else if i.1 = n + 1 then (Fin.last n).castSucc.castSucc
      else Fin.last (n + 2) :=
  rfl

/-- Variable-reindexing map for the consequent of $\mathbf{Col}_\varphi$. -/
def colConsMap (n : ℕ) (i : Fin (n + 3)) : Fin (n + 4) :=
  if h : i.1 < n then ⟨i.1, by omega⟩
  else if i.1 = n then (Fin.last (n + 2)).castSucc
  else if i.1 = n + 1 then (Fin.last n).castSucc.castSucc.castSucc
  else Fin.last (n + 3)

/-- Unfolding equation for `colConsMap`. -/
theorem colConsMap_apply (n : ℕ) (i : Fin (n + 3)) :
    colConsMap n i =
      if h : i.1 < n then ⟨i.1, by omega⟩
      else if i.1 = n then (Fin.last (n + 2)).castSucc
      else if i.1 = n + 1 then (Fin.last n).castSucc.castSucc.castSucc
      else Fin.last (n + 3) :=
  rfl

/-- $\mathbf{Col}_\varphi$:
$\forall w_1 \dots \forall w_n \forall y\,(\forall x \in y \exists z\,\varphi \to
\exists u \forall x \in y \exists z \in u\,\varphi)$
for a formula in context $\varphi[w_1, \dots, w_n, x, y, z]$. -/
def colSentence {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 3)) :
    FirstOrder.Language.setTheory.Sentence :=
  let ant := allMem (Fin.last n) (mapBoundVars (colAntMap n) φ).ex
  let cons := (allMem (Fin.last n).castSucc
    (exMem (Fin.last (n + 1)).castSucc (mapBoundVars (colConsMap n) φ))).ex
  allsFormula (n := n + 1) (ant.imp cons)

/-- Unfolding equation for `colSentence`. -/
theorem colSentence_def {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 3)) :
    colSentence φ =
      allsFormula (n := n + 1)
        ((allMem (Fin.last n) (mapBoundVars (colAntMap n) φ).ex).imp
          (allMem (Fin.last n).castSucc
            (exMem (Fin.last (n + 1)).castSucc (mapBoundVars (colConsMap n) φ))).ex) :=
  rfl

private theorem col_vec_eq {M : Type*} {n k : ℕ} (g : Fin (n + 3) → Fin k)
    (w : Fin n → M) (x y z : M) (xs : Fin k → M)
    (hw : ∀ j : Fin n, xs (g j.castSucc.castSucc.castSucc) = w j)
    (hx : xs (g (Fin.last n).castSucc.castSucc) = x)
    (hy : xs (g (Fin.last (n + 1)).castSucc) = y)
    (hz : xs (g (Fin.last (n + 2))) = z) :
    xs ∘ g = Fin.snoc (Fin.snoc (Fin.snoc w x) y) z := by
  ext i
  refine Fin.lastCases (by simpa using hz) (fun i₂ ↦ ?_) i
  refine Fin.lastCases (by simpa using hy) (fun i₁ ↦ ?_) i₂
  refine Fin.lastCases (by simpa using hx) (fun j ↦ ?_) i₁
  simpa using hw j

@[simp]
theorem realize_colSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 3)) :
    (colSentence φ).Realize M ↔
      ∀ (w : Fin n → M) (y : M),
        (∀ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, y] →
          ∃ z : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc w x) y) z)) →
        ∃ u : M, ∀ x : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![x, y] →
          ∃ z : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![z, u] ∧
            φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc w x) y) z) := by
  have hant : ∀ (w : Fin n → M) (y x z : M),
      (mapBoundVars (colAntMap n) φ).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc w y) x) z) ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc w x) y) z) := by
    intro w y x z
    rw [realize_mapBoundVars, col_vec_eq (colAntMap n) w x y z _
      (fun j ↦ by
        have h : colAntMap n j.castSucc.castSucc.castSucc = j.castSucc.castSucc.castSucc := by
          simp [colAntMap, j.isLt]; rfl
        rw [h]; simp)
      (by
        have h : colAntMap n (Fin.last n).castSucc.castSucc = (Fin.last (n + 1)).castSucc := by
          simp [colAntMap]
        rw [h]; simp)
      (by
        have h : colAntMap n (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.castSucc := by
          simp [colAntMap]
        rw [h]; simp)
      (by
        have h : colAntMap n (Fin.last (n + 2)) = Fin.last (n + 2) := by simp [colAntMap]
        rw [h]; simp)]
  have hcons : ∀ (w : Fin n → M) (y u x z : M),
      (mapBoundVars (colConsMap n) φ).Realize Empty.elim
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc w y) u) x) z) ↔
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc w x) y) z) := by
    intro w y u x z
    rw [realize_mapBoundVars, col_vec_eq (colConsMap n) w x y z _
      (fun j ↦ by
        have h : colConsMap n j.castSucc.castSucc.castSucc =
            j.castSucc.castSucc.castSucc.castSucc := by
          simp [colConsMap, j.isLt]; rfl
        rw [h]; simp)
      (by
        have h : colConsMap n (Fin.last n).castSucc.castSucc = (Fin.last (n + 2)).castSucc := by
          simp [colConsMap]
        rw [h]; simp)
      (by
        have h : colConsMap n (Fin.last (n + 1)).castSucc =
            (Fin.last n).castSucc.castSucc.castSucc := by
          simp [colConsMap]
        rw [h]; simp)
      (by
        have h : colConsMap n (Fin.last (n + 2)) = Fin.last (n + 3) := by simp [colConsMap]
        rw [h]; simp)]
  simp only [colSentence, realize_allsFormula, BoundedFormula.realize_imp, realize_allMem,
    BoundedFormula.realize_ex, realize_exMem, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun h w y ↦ ?_, fun h xs ↦ ?_⟩
  · simpa only [hant, hcons, Fin.snoc_last] using h (Fin.snoc w y)
  · rw [← Fin.snoc_init_self xs]
    simpa only [hant, hcons, Fin.snoc_last] using h (Fin.init xs) (xs (Fin.last n))

/-- $\mathbf{\in\textrm{-}Ind}_\varphi$:
$\forall w_1 \dots \forall w_n\,(\forall x\,(\forall y \in x\,\varphi[y/x] \to \varphi) \to
\forall x\,\varphi)$ for a formula in context $\varphi[w_1, \dots, w_n, x]$. -/
def memIndSentence {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    FirstOrder.Language.setTheory.Sentence :=
  let indStep := ((allMem (Fin.last n) (φ.liftAt 1 n)).imp φ).all
  allsFormula (indStep.imp φ.all)

/-- Unfolding equation for `memIndSentence`. -/
theorem memIndSentence_def {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    memIndSentence φ =
      allsFormula (((allMem (Fin.last n) (φ.liftAt 1 n)).imp φ).all.imp φ.all) :=
  rfl

@[simp]
theorem realize_memIndSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    (memIndSentence φ).Realize M ↔
      ∀ w : Fin n → M,
        (∀ x : M,
          (∀ y : M, Structure.RelMap FirstOrder.Language.setTheory.memSymb ![y, x] →
            φ.Realize Empty.elim (Fin.snoc w y)) →
          φ.Realize Empty.elim (Fin.snoc w x)) →
        ∀ x : M, φ.Realize Empty.elim (Fin.snoc w x) := by
  have hlift : ∀ (w : Fin n → M) (x y : M),
      (φ.liftAt 1 n).Realize Empty.elim (Fin.snoc (Fin.snoc w x) y) ↔
        φ.Realize Empty.elim (Fin.snoc w y) := by
    intro w x y
    rw [BoundedFormula.realize_liftAt_one (Nat.le_succ n)]
    refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [j.isLt]
  simp only [memIndSentence, realize_allsFormula, BoundedFormula.realize_imp,
    BoundedFormula.realize_all, realize_allMem, Fin.snoc_last, hlift]

/-- Index type of the nine axioms and axiom schemata of $\mathbf{IZF}$. -/
inductive IZFAxiom : Type where
  /-- Empty set ($\mathbf{Emp}$). -/
  | emp : IZFAxiom
  /-- Extensionality ($\mathbf{Ext}$). -/
  | ext : IZFAxiom
  /-- Pairing ($\mathbf{Pair}$). -/
  | pair : IZFAxiom
  /-- Union ($\mathbf{Union}$). -/
  | union : IZFAxiom
  /-- Powerset ($\mathbf{Pow}$). -/
  | pow : IZFAxiom
  /-- Infinity ($\mathbf{Inf}$). -/
  | inf : IZFAxiom
  /-- Separation schema ($\mathbf{Sep}_\varphi$). -/
  | sep {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 2)) : IZFAxiom
  /-- Collection schema ($\mathbf{Col}_\varphi$). -/
  | col {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 3)) : IZFAxiom
  /-- $\in$-Induction schema ($\mathbf{\in\textrm{-}Ind}_\varphi$). -/
  | memInd {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) : IZFAxiom

/-- The first-order `setTheory.Sentence` corresponding to each `IZFAxiom` instance. -/
def IZFAxiom.toSentence : IZFAxiom → FirstOrder.Language.setTheory.Sentence
  | .emp => empSentence
  | .ext => extSentence
  | .pair => pairSentence
  | .union => unionSentence
  | .pow => powSentence
  | .inf => infSentence
  | .sep φ => sepSentence φ
  | .col φ => colSentence φ
  | .memInd φ => memIndSentence φ

@[simp]
theorem IZFAxiom.toSentence_emp : IZFAxiom.emp.toSentence = empSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_ext : IZFAxiom.ext.toSentence = extSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_pair : IZFAxiom.pair.toSentence = pairSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_union : IZFAxiom.union.toSentence = unionSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_pow : IZFAxiom.pow.toSentence = powSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_inf : IZFAxiom.inf.toSentence = infSentence := rfl

@[simp]
theorem IZFAxiom.toSentence_sep {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 2)) :
    (IZFAxiom.sep φ).toSentence = sepSentence φ := rfl

@[simp]
theorem IZFAxiom.toSentence_col {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 3)) :
    (IZFAxiom.col φ).toSentence = colSentence φ := rfl

@[simp]
theorem IZFAxiom.toSentence_memInd {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty (n + 1)) :
    (IZFAxiom.memInd φ).toSentence = memIndSentence φ := rfl

/-- The first-order theory $\mathbf{IZF}$ consisting of all instances of the nine axioms. -/
def izfTheory : FirstOrder.Language.setTheory.Theory :=
  Set.range IZFAxiom.toSentence

/-- Double Negation Elimination schema $\forall \underline{x}\,(\neg\neg\varphi \to \varphi)$
for classical $\mathbf{ZF}$. -/
def dneSentence {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    FirstOrder.Language.setTheory.Sentence :=
  allsFormula (φ.not.not.imp φ)

/-- Unfolding equation for `dneSentence`. -/
theorem dneSentence_def {n : ℕ}
    (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    dneSentence φ = allsFormula (φ.not.not.imp φ) :=
  rfl

@[simp]
theorem realize_dneSentence {M : Type*} [FirstOrder.Language.setTheory.Structure M]
    {n : ℕ} (φ : FirstOrder.Language.setTheory.BoundedFormula Empty n) :
    (dneSentence φ).Realize M ↔
      ∀ xs : Fin n → M, ¬¬ φ.Realize Empty.elim xs → φ.Realize Empty.elim xs := by
  simp [dneSentence]

end Papers.arxiv_2301_11740
