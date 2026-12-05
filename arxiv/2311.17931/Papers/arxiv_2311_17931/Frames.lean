module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, "Model Theory of
   Ultrafinitism II: Deconstructing the Term Model (First Draft)", arXiv:2311.17931 (v1),
   https://arxiv.org/abs/2311.17931v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Syntax

import Mathlib.Data.Fintype.Order
import Mathlib.Order.CompleteLattice.Finset

/-!
# Esenin-Volpin Frames, Forcing Semantics, and Monotonicity

Formalizes intuitionistic first-order syntax over `FirstOrder.Language`, Esenin-Volpin frames
(`VolpinFrame`), the Esenin-Volpin forcing relation (`Forces`), depth-indexed validity (`KForces`),
the monotonicity lemma (`forces_mono`, `forces_mono_lt`), and a concrete branching finite Volpin
frame witness (`forkVolpinFrame`) corresponding to Section 2 (`main.tex:118-187`) of
`arXiv:2311.17931v1`.

## Main declarations

- `IntBoundedFormula`, `IntFormula`, `IntSentence`, `IntTheory`: intuitionistic first-order syntax
  over a canonical `FirstOrder.Language`, with primitive conjunction, disjunction, implication,
  falsum, equality, relations, universal quantifier, and existential quantifier.
- `VolpinFrame`, `VolpinFrame.evalTerm`, `Forces`, `ForcesSentence`, `worldDepth`, `maxDepth`,
  `KForces`: Esenin-Volpin frames, partial staged term evaluation, forcing, and $k$-validity.
- `forces_mono`, `forces_mono_lt`, `kForces_mono_fin`: monotonicity of Esenin-Volpin forcing.
- `forkVolpinFrame`, `exists_nontrivial_volpinFrame`: concrete branching finite Volpin frame.

## Source correspondence

- `main.tex:118-137` (Definition: Volpin Frames): `VolpinFrame`, `VolpinFrame.extensionsOf`.
- `main.tex:141-153` (Definition: Esenin-Volpin Forcing): `Forces`, `ForcesSentence`.
- `main.tex:157-161` (Definition: Validity): `worldDepth`, `maxDepth`, `KForces`.
- `main.tex:164-187` (Lemma: Monotonicity): `forces_mono_lt`, `forces_mono`.

## Formalization Notes

None in this module (predicate and domain persistence along `≤` are included as invoked in the
proof of Monotonicity at `main.tex:173`; see `README.md#formalization-notes` for downstream
results).
-/

public section

namespace Papers.arxiv_2311_17931

open FirstOrder FirstOrder.Language

universe u v w u' v'

/-! ### 1. First-Order Intuitionistic Syntax -/

/-- Intuitionistic first-order bounded formulas over a canonical `FirstOrder.Language` with free
variables indexed by `α` and `n` bound variables in scope (`Fin n`). -/
inductive IntBoundedFormula (L : FirstOrder.Language.{u, v}) (α : Type u') :
    ℕ → Type (max u v u') where
  /-- Falsum `⊥`. -/
  | falsum {n : ℕ} : IntBoundedFormula L α n
  /-- Term equality `t₁ = t₂`. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IntBoundedFormula L α n
  /-- Atomic predicate `R(t₁, ..., tₗ)`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IntBoundedFormula L α n
  /-- Intuitionistic conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Intuitionistic disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Universal quantification `∀ x, φ`. -/
  | all {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) : IntBoundedFormula L α n
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) : IntBoundedFormula L α n

/-- Open intuitionistic `L`-formulas with free variables in `α`. -/
abbrev IntFormula (L : FirstOrder.Language.{u, v}) (α : Type u') : Type (max u v u') :=
  IntBoundedFormula L α 0

/-- Closed intuitionistic `L`-sentences. -/
abbrev IntSentence (L : FirstOrder.Language.{u, v}) : Type (max u v) :=
  IntBoundedFormula L Empty 0

/-- Sets of closed intuitionistic `L`-sentences. -/
abbrev IntTheory (L : FirstOrder.Language.{u, v}) : Type (max u v) :=
  Set (IntSentence L)

namespace IntBoundedFormula

variable {L : FirstOrder.Language.{u, v}} {L' : FirstOrder.Language.{w, v'}}
variable {α : Type u'} {β : Type v'}

/-- `IntBoundedFormula` is inhabited by falsum. -/
instance instInhabited {n : ℕ} : Inhabited (IntBoundedFormula L α n) := ⟨.falsum⟩

/-- Intuitionistic verum `⊤ := ⊥ → ⊥`. -/
def top {n : ℕ} : IntBoundedFormula L α n := .imp .falsum .falsum

/-- Definitional unfolding of `IntBoundedFormula.top`. -/
lemma top_def {n : ℕ} : (top : IntBoundedFormula L α n) = .imp .falsum .falsum := by rfl

/-- Intuitionistic negation `¬ φ := φ → ⊥`. -/
def neg {n : ℕ} (φ : IntBoundedFormula L α n) : IntBoundedFormula L α n := .imp φ .falsum

/-- Definitional unfolding of `IntBoundedFormula.neg`. -/
lemma neg_def {n : ℕ} (φ : IntBoundedFormula L α n) : φ.neg = .imp φ .falsum := by rfl

/-- Intuitionistic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Definitional unfolding of `IntBoundedFormula.biimp`. -/
lemma biimp_def {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    φ.biimp ψ = .and (.imp φ ψ) (.imp ψ φ) := by rfl

/-- Nullary relation applied as a bounded formula. -/
def rel0 {n : ℕ} (R : L.Relations 0) : IntBoundedFormula L α n :=
  .rel R Fin.elim0

/-- Definitional unfolding of `IntBoundedFormula.rel0`. -/
lemma rel0_def {n : ℕ} (R : L.Relations 0) :
    (rel0 R : IntBoundedFormula L α n) = .rel R Fin.elim0 := by rfl

/-- Structural complexity (connective/quantifier depth) of a bounded formula. -/
def complexity : ∀ {n : ℕ}, IntBoundedFormula L α n → ℕ
  | _, .falsum | _, .equal _ _ | _, .rel _ _ => 0
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => max φ.complexity ψ.complexity + 1
  | _, .all φ | _, .ex φ => φ.complexity + 1

@[simp] lemma complexity_falsum {n : ℕ} :
    (falsum : IntBoundedFormula L α n).complexity = 0 := by rfl

@[simp] lemma complexity_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).complexity = 0 := by rfl

@[simp] lemma complexity_rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).complexity = 0 := by rfl

@[simp] lemma complexity_and {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.and ψ).complexity = max φ.complexity ψ.complexity + 1 := by rfl

@[simp] lemma complexity_or {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.or ψ).complexity = max φ.complexity ψ.complexity + 1 := by rfl

@[simp] lemma complexity_imp {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.imp ψ).complexity = max φ.complexity ψ.complexity + 1 := by rfl

@[simp] lemma complexity_all {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.all.complexity = φ.complexity + 1 := by rfl

@[simp] lemma complexity_ex {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.ex.complexity = φ.complexity + 1 := by rfl

@[simp] lemma complexity_top {n : ℕ} : (top : IntBoundedFormula L α n).complexity = 1 := by rfl

@[simp] lemma complexity_neg {n : ℕ} (φ : IntBoundedFormula L α n) :
    φ.neg.complexity = φ.complexity + 1 := by
  simp [neg_def]

@[simp] lemma complexity_rel0 {n : ℕ} (R : L.Relations 0) :
    (rel0 R : IntBoundedFormula L α n).complexity = 0 := by rfl

/-- Finite conjunction of a list of formulas (avoiding extra connectives on singletons). -/
def bigAnd {n : ℕ} : List (IntBoundedFormula L α n) → IntBoundedFormula L α n
  | [] => top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (bigAnd (ψ :: rest))

@[simp] lemma bigAnd_nil {n : ℕ} :
    (bigAnd ([] : List (IntBoundedFormula L α n))) = top := by rfl

@[simp] lemma bigAnd_singleton {n : ℕ} (φ : IntBoundedFormula L α n) : bigAnd [φ] = φ := by rfl

@[simp] lemma bigAnd_cons_cons {n : ℕ} (φ ψ : IntBoundedFormula L α n)
    (rest : List (IntBoundedFormula L α n)) :
    bigAnd (φ :: ψ :: rest) = .and φ (bigAnd (ψ :: rest)) := by rfl

/-- Finite disjunction of a list of formulas (avoiding extra connectives on singletons). -/
def bigOr {n : ℕ} : List (IntBoundedFormula L α n) → IntBoundedFormula L α n
  | [] => .falsum
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (bigOr (ψ :: rest))

@[simp] lemma bigOr_nil {n : ℕ} :
    (bigOr ([] : List (IntBoundedFormula L α n))) = .falsum := by rfl

@[simp] lemma bigOr_singleton {n : ℕ} (φ : IntBoundedFormula L α n) : bigOr [φ] = φ := by rfl

@[simp] lemma bigOr_cons_cons {n : ℕ} (φ ψ : IntBoundedFormula L α n)
    (rest : List (IntBoundedFormula L α n)) :
    bigOr (φ :: ψ :: rest) = .or φ (bigOr (ψ :: rest)) := by rfl

/-- Relabels free variables along `g : α → β`. -/
def relabel (g : α → β) : ∀ {n : ℕ}, IntBoundedFormula L α n → IntBoundedFormula L β n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id))
  | _, .rel R ts => .rel R fun i ↦ (ts i).relabel (Sum.map g id)
  | _, .and φ ψ => .and (φ.relabel g) (ψ.relabel g)
  | _, .or φ ψ => .or (φ.relabel g) (ψ.relabel g)
  | _, .imp φ ψ => .imp (φ.relabel g) (ψ.relabel g)
  | _, .all φ => .all (φ.relabel g)
  | _, .ex φ => .ex (φ.relabel g)

@[simp] lemma relabel_falsum (g : α → β) {n : ℕ} :
    (.falsum : IntBoundedFormula L α n).relabel g = .falsum := by rfl

@[simp] lemma relabel_equal (g : α → β) {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).relabel g =
      .equal (t₁.relabel (Sum.map g id)) (t₂.relabel (Sum.map g id)) := by rfl

@[simp] lemma relabel_rel (g : α → β) {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).relabel g = .rel R fun i ↦ (ts i).relabel (Sum.map g id) := by rfl

@[simp] lemma relabel_and (g : α → β) {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.and ψ).relabel g = (φ.relabel g).and (ψ.relabel g) := by rfl

@[simp] lemma relabel_or (g : α → β) {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.or ψ).relabel g = (φ.relabel g).or (ψ.relabel g) := by rfl

@[simp] lemma relabel_imp (g : α → β) {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.imp ψ).relabel g = (φ.relabel g).imp (ψ.relabel g) := by rfl

@[simp] lemma relabel_all (g : α → β) {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.all.relabel g = (φ.relabel g).all := by rfl

@[simp] lemma relabel_ex (g : α → β) {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.ex.relabel g = (φ.relabel g).ex := by rfl

@[simp] lemma complexity_relabel (g : α → β) {n : ℕ} (φ : IntBoundedFormula L α n) :
    (φ.relabel g).complexity = φ.complexity := by
  induction φ <;> simp [*]

/-- Substitutes bound variables `Fin m` with terms in `L.Term (α ⊕ Fin k)`. -/
def substBound : ∀ {m k : ℕ}, (Fin m → L.Term (α ⊕ Fin k)) →
    IntBoundedFormula L α m → IntBoundedFormula L α k
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ =>
    .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
      (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, _, σ, .rel R ts =>
    .rel R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ)
  | _, _, σ, .and φ ψ => .and (φ.substBound σ) (ψ.substBound σ)
  | _, _, σ, .or φ ψ => .or (φ.substBound σ) (ψ.substBound σ)
  | _, _, σ, .imp φ ψ => .imp (φ.substBound σ) (ψ.substBound σ)
  | _, k, σ, .all φ =>
    .all (φ.substBound
      (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last k)))))
  | _, k, σ, .ex φ =>
    .ex (φ.substBound
      (Fin.snoc (fun i ↦ (σ i).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last k)))))

@[simp] lemma complexity_substBound : ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (φ : IntBoundedFormula L α m), (φ.substBound σ).complexity = φ.complexity := by
  intro m k σ φ
  induction φ generalizing k with
  | falsum | equal | rel => unfold substBound; rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [substBound, ih₁, ih₂]
  | all _ ih | ex _ ih => simp [substBound, ih]

/-- Instantiates the outermost bound variable `Fin.last n` with `t : L.Term (α ⊕ Fin n)`. -/
def instLast {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    IntBoundedFormula L α n :=
  φ.substBound (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr i)) t)

lemma instLast_def {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) (t : L.Term (α ⊕ Fin n)) :
    φ.instLast t = φ.substBound (Fin.snoc (fun i : Fin n ↦ Term.var (Sum.inr i)) t) := by rfl

@[simp] lemma complexity_instLast {n : ℕ} (φ : IntBoundedFormula L α (n + 1))
    (t : L.Term (α ⊕ Fin n)) : (φ.instLast t).complexity = φ.complexity := by
  simp [instLast_def]

/-- Instantiates the bound variable of a unary bounded formula with a term `t : L.Term α`. -/
def inst0 (φ : IntBoundedFormula L α 1) (t : L.Term α) : IntFormula L α :=
  φ.instLast (t.relabel Sum.inl)

lemma inst0_def (φ : IntBoundedFormula L α 1) (t : L.Term α) :
    φ.inst0 t = φ.instLast (t.relabel Sum.inl) := by rfl

@[simp] lemma complexity_inst0 (φ : IntBoundedFormula L α 1) (t : L.Term α) :
    (φ.inst0 t).complexity = φ.complexity := by
  simp [inst0_def]

/-- Free variables occurring in a term `t : L.Term (α ⊕ Fin n)`. -/
def freeVarsTerm {n : ℕ} : L.Term (α ⊕ Fin n) → Set α
  | .var (.inl a) => {a}
  | .var (.inr _) => ∅
  | .func _ ts => ⋃ i, freeVarsTerm (ts i)

/-- Free variables occurring in a bounded formula `φ : IntBoundedFormula L α n`. -/
def freeVars : ∀ {n : ℕ}, IntBoundedFormula L α n → Set α
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => freeVarsTerm t₁ ∪ freeVarsTerm t₂
  | _, .rel _ ts => ⋃ i, freeVarsTerm (ts i)
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | _, .all φ | _, .ex φ => φ.freeVars

@[simp] lemma freeVars_falsum {n : ℕ} :
    (falsum : IntBoundedFormula L α n).freeVars = ∅ := by rfl

@[simp] lemma freeVars_and {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] lemma freeVars_or {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] lemma freeVars_imp {n : ℕ} (φ ψ : IntBoundedFormula L α n) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

@[simp] lemma freeVars_all {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.all.freeVars = φ.freeVars := by rfl

@[simp] lemma freeVars_ex {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) :
    φ.ex.freeVars = φ.freeVars := by rfl

/-- Translates a bounded formula along a language homomorphism `g : L →ᴸ L'`. -/
def onLHom (g : L →ᴸ L') : ∀ {n : ℕ}, IntBoundedFormula L α n → IntBoundedFormula L' α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, .rel R ts => .rel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .and φ ψ => .and (φ.onLHom g) (ψ.onLHom g)
  | _, .or φ ψ => .or (φ.onLHom g) (ψ.onLHom g)
  | _, .imp φ ψ => .imp (φ.onLHom g) (ψ.onLHom g)
  | _, .all φ => .all (φ.onLHom g)
  | _, .ex φ => .ex (φ.onLHom g)

@[simp] lemma complexity_onLHom (g : L →ᴸ L') {n : ℕ} (φ : IntBoundedFormula L α n) :
    (φ.onLHom g).complexity = φ.complexity := by
  induction φ <;> simp [onLHom, *]

end IntBoundedFormula

/-! ### 2. Esenin-Volpin Frames, Forcing Semantics, and Monotonicity -/

/-- An Esenin-Volpin frame over a first-order language `L`, finite rooted tree of worlds
`(W, ≤)`, and element universe `U`, with persistent domains and atomic interpretations. -/
structure VolpinFrame (L : FirstOrder.Language.{u, v}) (W : Type w) (U : Type u')
    [Finite W] [PartialOrder W] [OrderBot W] where
  /-- Tree property: predecessors of any world are linearly ordered. -/
  tree_pred_linear : ∀ w u₁ u₂ : W, u₁ ≤ w → u₂ ≤ w → u₁ ≤ u₂ ∨ u₂ ≤ u₁
  /-- Finite domain `D_w` assigned to each world `w`. -/
  dom : W → Set U
  /-- Each world's domain `D_w` is finite. -/
  dom_finite : ∀ w : W, (dom w).Finite
  /-- Each world's domain `D_w` is nonempty. -/
  dom_nonempty : ∀ w : W, (dom w).Nonempty
  /-- Domains persist along world extensions `w ≤ w'`. -/
  dom_mono : ∀ {w w' : W}, w ≤ w' → dom w ⊆ dom w'
  /-- Distinguished subdomain `δ(w) ⊆ D_w` at each world `w`. -/
  delta : W → Set U
  /-- Subdomain inclusion `δ(w) ⊆ D_w`. -/
  delta_subset : ∀ w : W, delta w ⊆ dom w
  /-- Predicate interpretations `χᵢ : W × U^{nᵢ} → {0, 1}`. -/
  relInterp : ∀ {n : ℕ}, L.Relations n → W → (Fin n → U) → Bool
  /-- Predicate truth persists upward along `w ≤ w'`. -/
  rel_mono : ∀ {n : ℕ} (R : L.Relations n) {w w' : W} (a : Fin n → U),
    w ≤ w' → relInterp R w a = true → relInterp R w' a = true
  /-- Partial function and constant interpretations (`λⱼ` for `n ≥ 1`, `κₗ` for `n = 0`). -/
  funInterp : ∀ {n : ℕ}, L.Functions n → W → (Fin n → U) → Option U
  /-- Defined function values at world `w` belong to `dom w`. -/
  fun_mem_dom : ∀ {n : ℕ} (f : L.Functions n) (w : W) (a : Fin n → U) (b : U),
    funInterp f w a = some b → b ∈ dom w
  /-- Defined function values persist upward along `w ≤ w'`. -/
  fun_mono : ∀ {n : ℕ} (f : L.Functions n) {w w' : W} (a : Fin n → U) (b : U),
    w ≤ w' → funInterp f w a = some b → funInterp f w' a = some b
  /-- One-step term generation: one-step applications of functions to elements present at `w`
  exist in every strict successor `w' > w`. -/
  fun_oneStep : ∀ {n : ℕ} (f : L.Functions n) {w w' : W} (a : Fin n → U),
    w < w' → (∀ i : Fin n, a i ∈ dom w) → (funInterp f w' a).isSome

namespace VolpinFrame

variable {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
variable [Finite W] [PartialOrder W] [OrderBot W]

/-- Extensions `R(w) = {v | w ≤ v}` of a world `w`. -/
def extensionsOf (_M : VolpinFrame L W U) (w : W) : Set W := Set.Ici w

lemma extensionsOf_def (M : VolpinFrame L W U) (w : W) :
    M.extensionsOf w = Set.Ici w := by rfl

@[simp] lemma mem_extensionsOf_iff (M : VolpinFrame L W U) {w v : W} :
    v ∈ M.extensionsOf w ↔ w ≤ v := by rfl

/-- Partial staged evaluation of a first-order term at world `w` under bound assignment `ρ`. -/
noncomputable def evalTerm (M : VolpinFrame L W U) (w : W) {n : ℕ} (ρ : Fin n → U) :
    L.Term (Empty ⊕ Fin n) → Option U
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => by classical exact if ρ i ∈ M.dom w then some (ρ i) else none
  | .func f ts => by
    classical
    exact if h : ∀ i, (evalTerm M w ρ (ts i)).isSome then
      M.funInterp f w (fun i ↦ Option.get (evalTerm M w ρ (ts i)) (h i))
    else none

@[simp] lemma evalTerm_var_inr (M : VolpinFrame L W U) (w : W) {n : ℕ} (ρ : Fin n → U)
    (i : Fin n) :
    M.evalTerm w ρ (.var (.inr i)) =
      by classical exact if ρ i ∈ M.dom w then some (ρ i) else none := by rfl

lemma evalTerm_func_def (M : VolpinFrame L W U) (w : W) {n l : ℕ} (ρ : Fin n → U)
    (f : L.Functions l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    M.evalTerm w ρ (.func f ts) = by
      classical
      exact if h : ∀ i, (evalTerm M w ρ (ts i)).isSome then
        M.funInterp f w (fun i ↦ Option.get (evalTerm M w ρ (ts i)) (h i))
      else none := by rfl

lemma evalTerm_mem_dom (M : VolpinFrame L W U) {w : W} {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) {b : U}
    (h : M.evalTerm w ρ t = some b) : b ∈ M.dom w := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · unfold evalTerm at h
      split_ifs at h with hmem
      cases h
      exact hmem
  | func f ts ih =>
    unfold evalTerm at h
    split_ifs at h with hall
    exact M.fun_mem_dom f w _ b h

lemma evalTerm_mono (M : VolpinFrame L W U) {w w' : W} (hww' : w ≤ w') {n : ℕ}
    (t : L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) {b : U}
    (h : M.evalTerm w ρ t = some b) : M.evalTerm w' ρ t = some b := by
  induction t generalizing b with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · unfold evalTerm at h ⊢
      split_ifs at h with hmem
      cases h
      simp only [M.dom_mono hww' hmem, ↓reduceIte]
  | func f ts ih =>
    unfold evalTerm at h ⊢
    split_ifs at h with hall
    have hall' : ∀ i, (M.evalTerm w' ρ (ts i)).isSome := by
      intro i
      rcases Option.isSome_iff_exists.mp (hall i) with ⟨ai, hai⟩
      rw [ih i hai]
      rfl
    split_ifs
    have heq : (fun i ↦ Option.get (M.evalTerm w' ρ (ts i)) (by
          rcases Option.isSome_iff_exists.mp (hall i) with ⟨ai, hai⟩
          rw [ih i hai]; rfl)) =
        (fun i ↦ Option.get (M.evalTerm w ρ (ts i)) (hall i)) := by
      ext i
      rcases Option.isSome_iff_exists.mp (hall i) with ⟨ai, hai⟩
      have hai' := ih i hai
      have h1 : ∀ {o : Option U} (ho : o.isSome), o = some ai → Option.get o ho = ai := by
        rintro _ _ rfl; rfl
      rw [h1 _ hai', h1 _ hai]
    rw [heq]
    exact M.fun_mono f _ b hww' h

end VolpinFrame

section ForcingAndValidity

variable {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
variable [Finite W] [PartialOrder W] [OrderBot W]

/-- Esenin-Volpin forcing `w ⊨ φ`. -/
def Forces (M : VolpinFrame L W U) :
    ∀ {n : ℕ}, IntBoundedFormula L Empty n → (Fin n → U) → W → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, ρ, w => ∃ b, M.evalTerm w ρ t₁ = some b ∧ M.evalTerm w ρ t₂ = some b
  | _, .rel R ts, ρ, w =>
    ∃ a, (∀ i, M.evalTerm w ρ (ts i) = some (a i)) ∧ M.relInterp R w a = true
  | _, .and φ ψ, ρ, w =>
    ∃ w₁ w₂ : W, w₁ < w ∧ w₂ < w ∧ Forces M φ ρ w₁ ∧ Forces M ψ ρ w₂
  | _, .or φ ψ, ρ, w =>
    ∃ w₁ : W, w₁ < w ∧ (Forces M φ ρ w₁ ∨ Forces M ψ ρ w₁)
  | _, .imp φ ψ, ρ, w =>
    ∀ w₁ : W, w ≤ w₁ → (∃ w₂ : W, w₂ < w₁ ∧ Forces M φ ρ w₂) → Forces M ψ ρ w₁
  | _, .all φ, ρ, w =>
    ∀ w₁ : W, w ≤ w₁ → ∀ a ∈ M.dom w₁, Forces M φ (Fin.snoc ρ a) w₁
  | _, .ex φ, ρ, w =>
    ∃ w₁ : W, w₁ < w ∧ ∃ a ∈ M.dom w₁, Forces M φ (Fin.snoc ρ a) w₁

/-- Esenin-Volpin forcing for closed sentences. -/
def ForcesSentence (M : VolpinFrame L W U) (w : W) (φ : IntSentence L) : Prop :=
  Forces M φ Fin.elim0 w

lemma forcesSentence_def (M : VolpinFrame L W U) (w : W) (φ : IntSentence L) :
    ForcesSentence M w φ = Forces M φ Fin.elim0 w := by rfl

@[simp] lemma forces_falsum (M : VolpinFrame L W U) {n : ℕ} (ρ : Fin n → U) (w : W) :
    Forces M .falsum ρ w ↔ False := by simp [Forces]

@[simp] lemma forces_equal (M : VolpinFrame L W U) {n : ℕ}
    (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) (w : W) :
    Forces M (.equal t₁ t₂) ρ w ↔
      ∃ b, M.evalTerm w ρ t₁ = some b ∧ M.evalTerm w ρ t₂ = some b := by simp [Forces]

@[simp] lemma forces_rel (M : VolpinFrame L W U) {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (Empty ⊕ Fin n)) (ρ : Fin n → U) (w : W) :
    Forces M (.rel R ts) ρ w ↔
      ∃ a, (∀ i, M.evalTerm w ρ (ts i) = some (a i)) ∧ M.relInterp R w a = true := by simp [Forces]

@[simp] lemma forces_top (M : VolpinFrame L W U) {n : ℕ} (ρ : Fin n → U) (w : W) :
    Forces M .top ρ w ↔ True := by
  rw [IntBoundedFormula.top_def]
  simp [Forces]

@[simp] lemma forces_neg (M : VolpinFrame L W U) {n : ℕ}
    (φ : IntBoundedFormula L Empty n) (ρ : Fin n → U) (w : W) :
    Forces M φ.neg ρ w ↔ ∀ w₁ : W, w ≤ w₁ → ¬ ∃ w₂ : W, w₂ < w₁ ∧ Forces M φ ρ w₂ := by
  rw [IntBoundedFormula.neg_def]
  simp [Forces]

@[simp] lemma forces_rel0 (M : VolpinFrame L W U) {n : ℕ} (R : L.Relations 0)
    (ρ : Fin n → U) (w : W) :
    Forces M (.rel0 R) ρ w ↔ M.relInterp R w Fin.elim0 = true := by
  rw [IntBoundedFormula.rel0_def]
  simp only [Forces]
  constructor
  · rintro ⟨a, _, ha⟩
    rwa [show Fin.elim0 = a from Subsingleton.elim _ _]
  · intro h
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h⟩

@[simp] lemma forces_and (M : VolpinFrame L W U) {n : ℕ} (φ ψ : IntBoundedFormula L Empty n)
    (ρ : Fin n → U) (w : W) :
    Forces M (.and φ ψ) ρ w ↔
      ∃ w₁ w₂ : W, w₁ < w ∧ w₂ < w ∧ Forces M φ ρ w₁ ∧ Forces M ψ ρ w₂ := by
  simp only [Forces]

@[simp] lemma forces_or (M : VolpinFrame L W U) {n : ℕ} (φ ψ : IntBoundedFormula L Empty n)
    (ρ : Fin n → U) (w : W) :
    Forces M (.or φ ψ) ρ w ↔
      ∃ w₁ : W, w₁ < w ∧ (Forces M φ ρ w₁ ∨ Forces M ψ ρ w₁) := by
  simp only [Forces]

@[simp] lemma forces_imp (M : VolpinFrame L W U) {n : ℕ} (φ ψ : IntBoundedFormula L Empty n)
    (ρ : Fin n → U) (w : W) :
    Forces M (.imp φ ψ) ρ w ↔
      ∀ w₁ : W, w ≤ w₁ → (∃ w₂ : W, w₂ < w₁ ∧ Forces M φ ρ w₂) → Forces M ψ ρ w₁ := by
  simp only [Forces]

@[simp] lemma forces_all (M : VolpinFrame L W U) {n : ℕ} (φ : IntBoundedFormula L Empty (n + 1))
    (ρ : Fin n → U) (w : W) :
    Forces M (.all φ) ρ w ↔
      ∀ w₁ : W, w ≤ w₁ → ∀ a ∈ M.dom w₁, Forces M φ (Fin.snoc ρ a) w₁ := by
  simp only [Forces]

@[simp] lemma forces_ex (M : VolpinFrame L W U) {n : ℕ} (φ : IntBoundedFormula L Empty (n + 1))
    (ρ : Fin n → U) (w : W) :
    Forces M (.ex φ) ρ w ↔
      ∃ w₁ : W, w₁ < w ∧ ∃ a ∈ M.dom w₁, Forces M φ (Fin.snoc ρ a) w₁ := by
  simp only [Forces]

/-- Lemma (Monotonicity, weak order form): forcing persists upward along `w ≤ w'`. -/
theorem forces_mono {M : VolpinFrame L W U} {n : ℕ} {φ : IntBoundedFormula L Empty n}
    {ρ : Fin n → U} {w w' : W} (hww' : w ≤ w') (h : Forces M φ ρ w) :
    Forces M φ ρ w' := by
  cases φ with
  | falsum => exact h
  | equal t₁ t₂ =>
    simp only [Forces] at h ⊢
    rcases h with ⟨b, hb₁, hb₂⟩
    exact ⟨b, M.evalTerm_mono hww' t₁ ρ hb₁, M.evalTerm_mono hww' t₂ ρ hb₂⟩
  | rel R ts =>
    simp only [Forces] at h ⊢
    rcases h with ⟨a, ha, hrel⟩
    exact ⟨a, fun i ↦ M.evalTerm_mono hww' (ts i) ρ (ha i), M.rel_mono R a hww' hrel⟩
  | and φ ψ =>
    rw [forces_and] at h ⊢
    rcases h with ⟨w₁, w₂, hw₁, hw₂, h₁, h₂⟩
    exact ⟨w₁, w₂, lt_of_lt_of_le hw₁ hww', lt_of_lt_of_le hw₂ hww', h₁, h₂⟩
  | or φ ψ =>
    rw [forces_or] at h ⊢
    rcases h with ⟨w₁, hw₁, h₁⟩
    exact ⟨w₁, lt_of_lt_of_le hw₁ hww', h₁⟩
  | imp φ ψ =>
    rw [forces_imp] at h ⊢
    intro w₁ hw'₁ hex
    exact h w₁ (le_trans hww' hw'₁) hex
  | all φ =>
    rw [forces_all] at h ⊢
    intro w₁ hw'₁ a ha
    exact h w₁ (le_trans hww' hw'₁) a ha
  | ex φ =>
    rw [forces_ex] at h ⊢
    rcases h with ⟨w₁, hw₁, h₁⟩
    exact ⟨w₁, lt_of_lt_of_le hw₁ hww', h₁⟩

/-- Lemma (Monotonicity, strict order form): if `w` forces `φ` and `w < w'`, then `w'` forces
`φ`. -/
theorem forces_mono_lt {M : VolpinFrame L W U} {n : ℕ} {φ : IntBoundedFormula L Empty n}
    {ρ : Fin n → U} {w w' : W} (hww' : w < w') (h : Forces M φ ρ w) :
    Forces M φ ρ w' :=
  forces_mono (le_of_lt hww') h

end ForcingAndValidity

section WorldDepth

variable {W : Type w} [PartialOrder W]

/-- Tree depth of world `w` (number of strict ancestors `u < w`; root `⊥` has depth `0`). -/
noncomputable def worldDepth (w : W) : ℕ :=
  (Set.Iio w).ncard

lemma worldDepth_def (w : W) : worldDepth w = (Set.Iio w).ncard := by rfl

@[simp] lemma worldDepth_bot [OrderBot W] : worldDepth (⊥ : W) = 0 := by
  rw [worldDepth_def]
  have h : Set.Iio (⊥ : W) = ∅ := by ext x; simp
  rw [h, Set.ncard_empty]

lemma worldDepth_lt_of_lt [Finite W] {u w : W} (huw : u < w) : worldDepth u < worldDepth w := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun x hx ↦ lt_trans hx huw, ?_⟩
  intro hsub
  exact absurd (hsub huw) (lt_irrefl u)

lemma worldDepth_fin {k : ℕ} (i : Fin (k + 1)) : worldDepth i = i.val := by
  rw [worldDepth_def]
  have hIio : Set.Iio i = {j : Fin (k + 1) | j.val < i.val} := rfl
  have hbij : Set.ncard {j : Fin (k + 1) | j.val < i.val} = i.val := by
    let s : Finset (Fin (k + 1)) := Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < i.val)
    have hs : (s : Set (Fin (k + 1))) = {j : Fin (k + 1) | j.val < i.val} := by
      ext j; simp [s]
    rw [← hs, Set.ncard_coe_finset]
    let e : s ≃ Fin i.val :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val, by simpa [s] using hj⟩
        invFun := fun m ↦ ⟨⟨m.val, lt_trans m.isLt i.isLt⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩)⟩
        left_inv := fun ⟨j, hj⟩ ↦ rfl
        right_inv := fun m ↦ rfl }
    simpa [Fintype.card_fin] using Fintype.card_congr e
  exact hIio ▸ hbij

end WorldDepth

section Validity

variable {L : FirstOrder.Language.{u, v}} {W : Type w} {U : Type u'}
variable [Finite W] [PartialOrder W] [OrderBot W]

/-- Maximal world depth of an Esenin-Volpin model. -/
noncomputable def maxDepth (_M : VolpinFrame L W U) : ℕ := by
  classical
  let _ := Fintype.ofFinite W
  exact (Finset.univ : Finset W).sup worldDepth

lemma worldDepth_le_maxDepth (M : VolpinFrame L W U) (w : W) : worldDepth w ≤ maxDepth M := by
  classical
  unfold maxDepth
  let _ := Fintype.ofFinite W
  exact Finset.le_sup (Finset.mem_univ w)

lemma exists_worldDepth_eq_maxDepth (M : VolpinFrame L W U) :
    ∃ w : W, worldDepth w = maxDepth M := by
  classical
  unfold maxDepth
  let _ := Fintype.ofFinite W
  obtain ⟨w, _, hw⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset W) Finset.univ_nonempty worldDepth
  exact ⟨w, hw.symm⟩

/-- Validity / $k$-forcing (`M ⊩_k φ`): `k` is at most the maximal depth of `M`, and every
world of depth `k` forces `φ`. -/
def KForces (M : VolpinFrame L W U) (k : ℕ) (φ : IntSentence L) : Prop :=
  k ≤ maxDepth M ∧ ∀ w : W, worldDepth w = k → ForcesSentence M w φ

lemma kForces_def (M : VolpinFrame L W U) (k : ℕ) (φ : IntSentence L) :
    KForces M k φ = (k ≤ maxDepth M ∧ ∀ w : W, worldDepth w = k → ForcesSentence M w φ) := by
  rfl

/-- In a linear-chain Volpin frame `Fin (k + 1)`, `KForces M k φ` reduces to forcing at
`Fin.last k`. -/
lemma kForces_fin_last_iff {k : ℕ} (M : VolpinFrame L (Fin (k + 1)) U) (φ : IntSentence L) :
    KForces M k φ ↔ ForcesSentence M (Fin.last k) φ := by
  rw [kForces_def]
  constructor
  · rintro ⟨_, h⟩
    exact h (Fin.last k) (by simp [worldDepth_fin])
  · intro hlast
    refine ⟨?_, ?_⟩
    · have := worldDepth_le_maxDepth M (Fin.last k)
      simpa [worldDepth_fin] using this
    · intro w hw
      rw [worldDepth_fin] at hw
      have hweq : w = Fin.last k := Fin.ext hw
      subst hweq
      exact hlast

/-- Monotonicity along depths in a linear chain `Fin (n + 1)`: $k$-forcing propagates to
`k' ≥ k`. -/
theorem kForces_mono_fin {n k k' : ℕ} (M : VolpinFrame L (Fin (n + 1)) U)
    {φ : IntSentence L} (hkk' : k ≤ k') (hk' : k' ≤ n) (h : KForces M k φ) :
    KForces M k' φ := by
  rw [kForces_def] at h ⊢
  refine ⟨?_, ?_⟩
  · have := worldDepth_le_maxDepth M ⟨k', Nat.lt_succ_of_le hk'⟩
    simpa [worldDepth_fin] using this
  · intro w hw
    rw [worldDepth_fin] at hw
    have hk : k ≤ n := le_trans hkk' hk'
    have hwk : ForcesSentence M ⟨k, Nat.lt_succ_of_le hk⟩ φ :=
      h.2 ⟨k, Nat.lt_succ_of_le hk⟩ (by simp [worldDepth_fin])
    exact forces_mono (show (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≤ w by
      change k ≤ w.val; omega) hwk

end Validity

/-! ### 3. Non-Vacuity Witness: Branching Finite Volpin Frame -/

section Witnesses

/-- A minimal 4-world branching finite rooted tree (`root < left < top`, `root < right`). -/
inductive ForkWorld : Type
  | root | left | right | top
  deriving DecidableEq

namespace ForkWorld

/-- Equivalence `ForkWorld ≃ Fin 4`. -/
def equivFin : ForkWorld ≃ Fin 4 where
  toFun | root => 0 | left => 1 | right => 2 | top => 3
  invFun | 0 => root | 1 => left | 2 => right | 3 => top
  left_inv w := by cases w <;> rfl
  right_inv i := by rcases i with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega

instance instFinite : Finite ForkWorld := Finite.of_equiv (Fin 4) equivFin.symm

/-- Decidable tree ancestor relation on `ForkWorld`. -/
def leBool (u v : ForkWorld) : Bool :=
  u == v || u == .root || (u == .left && v == .top)

instance instPartialOrder : PartialOrder ForkWorld where
  le u v := leBool u v = true
  le_refl u := by cases u <;> decide
  le_trans u v w h₁ h₂ := by cases u <;> cases v <;> cases w <;> simp_all [leBool]
  le_antisymm u v h₁ h₂ := by cases u <;> cases v <;> simp_all [leBool]

instance instDecidableLE : DecidableRel (· ≤ · : ForkWorld → ForkWorld → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (leBool u v = true))

instance instOrderBot : OrderBot ForkWorld where
  bot := root
  bot_le w := by cases w <;> decide

lemma tree_pred_linear (w u₁ u₂ : ForkWorld) (h₁ : u₁ ≤ w) (h₂ : u₂ ≤ w) :
    u₁ ≤ u₂ ∨ u₂ ≤ u₁ := by
  cases w <;> cases u₁ <;> cases u₂ <;> simp_all [LE.le, leBool]

end ForkWorld

/-- Minimal relational language with one unary predicate and one nullary constant. -/
@[expose] def toyUnaryLang : FirstOrder.Language.{0, 0} where
  Functions n := match n with | 0 => Unit | _ + 1 => Empty
  Relations n := match n with | 1 => Unit | _ => Empty

/-- Concrete branching non-degenerate Volpin frame of depth `2` over `toyUnaryLang`. -/
noncomputable def forkVolpinFrame : VolpinFrame toyUnaryLang ForkWorld ℕ where
  tree_pred_linear := ForkWorld.tree_pred_linear
  dom
    | .root => {0}
    | .left => {0, 1}
    | .right => {0, 2}
    | .top => {0, 1, 2}
  dom_finite w := by
    cases w <;> simp only [Set.finite_singleton, Set.Finite.insert]
  dom_nonempty w := by
    cases w <;> exact ⟨0, by simp⟩
  dom_mono {w w'} hww' := by
    intro x hx
    cases w <;> cases w' <;> simp_all [LE.le, ForkWorld.leBool]; tauto
  delta
    | .root => {0}
    | .left => {0, 1}
    | .right => {0, 2}
    | .top => {0, 1, 2}
  delta_subset _ := Set.Subset.rfl
  relInterp {n} _ w a :=
    match n with
    | 1 => decide (a 0 ≠ 0 ∧ (w = .left ∨ w = .top → a 0 = 1) ∧ (w = .right → a 0 = 2) ∧
        (w ≠ .root))
    | _ => false
  rel_mono {n} R {w w'} a hww' h := by
    cases n with
    | zero => exact Empty.elim R
    | succ m =>
      cases m with
      | zero =>
        cases w <;> cases w' <;> simp_all [LE.le, ForkWorld.leBool]
      | succ _ => exact Empty.elim R
  funInterp {n} f _ _ :=
    match n with
    | 0 => some 0
    | _ + 1 => Empty.elim f
  fun_mem_dom {n} f w _ b h := by
    cases n with
    | zero =>
      cases h
      cases w <;> simp
    | succ _ => exact Empty.elim f
  fun_mono {n} f _ _ _ _ _ h := by
    cases n with
    | zero => exact h
    | succ _ => exact Empty.elim f
  fun_oneStep {n} f _ _ _ _ _ := by
    cases n with
    | zero => rfl
    | succ _ => exact Empty.elim f

/-- Non-vacuity witness: there exists a non-degenerate branching Esenin-Volpin frame of depth
at least `2` with incomparable worlds and non-trivial domains. -/
theorem exists_nontrivial_volpinFrame :
    ∃ (W : Type) (_ : Finite W) (_ : PartialOrder W) (_ : OrderBot W)
      (M : VolpinFrame toyUnaryLang W ℕ),
      2 ≤ maxDepth M ∧ ∃ w₁ w₂ : W, ¬ (w₁ ≤ w₂) ∧ ¬ (w₂ ≤ w₁) := by
  refine ⟨ForkWorld, inferInstance, inferInstance, inferInstance, forkVolpinFrame, ?_,
    ForkWorld.left, ForkWorld.right, by decide, by decide⟩
  have hlt1 : ForkWorld.root < ForkWorld.left := lt_of_le_of_ne (by decide) (by decide)
  have hlt2 : ForkWorld.left < ForkWorld.top := lt_of_le_of_ne (by decide) (by decide)
  have hd1 := worldDepth_lt_of_lt hlt1
  have hd2 := worldDepth_lt_of_lt hlt2
  have hle := worldDepth_le_maxDepth forkVolpinFrame ForkWorld.top
  omega

end Witnesses

end Papers.arxiv_2311_17931
