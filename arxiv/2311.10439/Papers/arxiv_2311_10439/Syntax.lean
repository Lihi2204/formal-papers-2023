module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Schwartzentruber, Brigitte Pientka,
   "Semi-Automation of Meta-Theoretic Proofs in Beluga", arXiv:2311.10439,
   https://arxiv.org/abs/2311.10439, DOI: https://doi.org/10.4204/EPTCS.396.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Syntax, Renamings, and Canonicality for Beluga's Two-Level Logic

This module formalizes the grammar of Section 2.2.1 (`main.tex:437-565`) of
*Semi-Automation of Meta-Theoretic Proofs in Beluga* (`arXiv:2311.10439`,
Johanna Schwartzentruber and Brigitte Pientka):

- **Contextual LF**: atomic types `P`, LF types `A` (separating non-dependent implications
  `A → B` from dependent universal quantifiers `Π x̂:A. B` per `main.tex:586-590`), neutral
  terms `R`, normal terms `M`, simultaneous substitutions `σ`, and LF contexts `Ψ` with
  proof-relevant (`x:A`) and parameter (`x̂:A`) entries over either the empty base `·` or a
  context variable `ψ`.
- **Meta-level**: erased contexts `Ψ̂`, meta-terms `C`, context schemas `G`, meta-types `U`,
  and meta-contexts `Δ`.
- **Computation layer**: computation types `τ`, computation expressions `E`, and computation
  contexts `Γ`.

Variable binding uses de Bruijn indices across two disjoint namespaces: LF variables (renamed by
`renLF*`) and meta/context variables (renamed by `renMeta*`). Simple-type skeletons (`SimpleTy`)
drive hereditary substitution and the canonical η-long well-formedness predicates (`Canon*`)
matching the paper's restriction to canonical objects (`main.tex:442-444`).
-/

public section

namespace Papers.arxiv_2311_10439

/-! ## Simple Type Skeletons and Core Grammar -/

/-- Simple type skeletons obtained by erasing dependencies from LF types, used to guide
hereditary substitution and canonical η-longness. -/
inductive SimpleTy where
  /-- Base (atomic) simple type skeleton. -/
  | base : SimpleTy
  /-- Function simple type skeleton. -/
  | arr (dom cod : SimpleTy) : SimpleTy
  deriving DecidableEq, Repr

/-- Structural size of a simple type skeleton, strictly decreasing on domain/codomain. -/
@[expose] def SimpleTy.size : SimpleTy → Nat
  | .base => 1
  | .arr a b => a.size + b.size + 1

/-- Base of an LF context: either the empty context `·` or a context variable `ψ` indexed in `Δ`. -/
inductive LFBase where
  /-- Empty LF context base `·`. -/
  | empty : LFBase
  /-- Context variable base `ψ` (de Bruijn index into `Δ`). -/
  | cvar (ψ : Nat) : LFBase
  deriving DecidableEq, Repr

/-- Erased LF context `Ψ̂` recording the context base and the number of bound variables. -/
@[ext] structure ErasedCtx where
  /-- Context base (`·` or `ψ`). -/
  base : LFBase
  /-- Number of explicit LF variable declarations above `base`. -/
  len : Nat
  deriving DecidableEq, Repr

mutual
  /-- Neutral contextual LF terms `R ::= x | c | R N | u[σ]` (`main.tex:457`). -/
  inductive Neutral where
    /-- Bound LF variable `x` or `x̂` (de Bruijn index). -/
    | var (idx : Nat) : Neutral
    /-- Global LF term constant `c ∈ Σ`. -/
    | const (c : Nat) : Neutral
    /-- Neutral application `R N`. -/
    | app (r : Neutral) (n : Normal) : Neutral
    /-- Contextual meta-variable `u[σ]` with postponed simultaneous substitution `σ`. -/
    | mvar (u : Nat) (σ : LFSubst) : Neutral
    deriving DecidableEq, Repr

  /-- Normal (canonical) contextual LF terms `M, N ::= R | λ x. M` (`main.tex:459`). -/
  inductive Normal where
    /-- Neutral term embedded as a normal term. -/
    | neut (r : Neutral) : Normal
    /-- Function abstraction `λ x. M`. -/
    | lam (body : Normal) : Normal
    deriving DecidableEq, Repr

  /-- Simultaneous LF substitutions `σ ::= · | wk_ψ | σ, M` (`main.tex:453`). -/
  inductive LFSubst where
    /-- Empty substitution `·`. -/
    | empty : LFSubst
    /-- Weakening substitution `wk_ψ` for context variable `ψ`. -/
    | wk (ψ : Nat) : LFSubst
    /-- Extension `(σ, M)` mapping the newest variable to `M`. -/
    | snoc (σ : LFSubst) (m : Normal) : LFSubst
    deriving DecidableEq, Repr
end

/-- Atomic LF types `P, Q ::= a M₁ ... Mₙ` (`main.tex:453`). -/
@[ext] structure Atom where
  /-- Type-family constant identifier `a`. -/
  head : Nat
  /-- Normal term indices `M₁, ..., Mₙ`. -/
  args : List Normal
  deriving DecidableEq, Repr

/-- LF types `A, B ::= P | A → B | Π x̂:A. B` (`main.tex:455, 586-590`).
Non-dependent implication `imp` binds no LF variable in its codomain, while dependent
universal quantification `pi` binds LF de Bruijn index `0` in `cod`. -/
inductive LFType where
  /-- Atomic LF type `P`. -/
  | atom (P : Atom) : LFType
  /-- Non-dependent implication `A → B`. -/
  | imp (dom cod : LFType) : LFType
  /-- Dependent universal quantification `Π x̂:A. B`. -/
  | pi (dom cod : LFType) : LFType
  deriving DecidableEq, Repr

/-- Erase dependencies from an LF type to obtain its simple type skeleton. -/
@[expose] def LFType.erase : LFType → SimpleTy
  | .atom _ => .base
  | .imp a b => .arr a.erase b.erase
  | .pi a b => .arr a.erase b.erase

/-- Distinction between proof-relevant (`x:A`) and parameter (`x̂:A`) LF assumptions
(`main.tex:595-601`). -/
inductive EntryKind where
  /-- Proof-relevant assumption `x:A` introduced by `→ R` (usable in `init^Ψ` / focusing). -/
  | proof : EntryKind
  /-- Parameter assumption `x̂:A` introduced by `Π R` (not usable for proof search focus). -/
  | param : EntryKind
  deriving DecidableEq, Repr

/-- Single LF context binding `x:A` or `x̂:A`. -/
@[ext] structure LFEntry where
  /-- Whether the assumption is proof-relevant or a parameter. -/
  kind : EntryKind
  /-- LF type of the binding, scoped to the prefix context before this entry. -/
  ty : LFType
  deriving DecidableEq, Repr

/-- LF context `Ψ, Φ ::= · | ψ | Ψ, x:A | Ψ, x̂:A` (`main.tex:455, 598`).
`entries` stores bindings newest-first (head = LF de Bruijn index `0`). -/
@[ext] structure LFCtx where
  /-- Base of the LF context (`·` or `ψ`). -/
  base : LFBase
  /-- Explicit LF bindings, head = index `0`. -/
  entries : List LFEntry
  deriving DecidableEq, Repr

/-- Empty LF context `·`. -/
@[expose] def LFCtx.empty : LFCtx := ⟨.empty, []⟩

/-- LF context consisting solely of context variable `ψ`. -/
@[expose] def LFCtx.ofCVar (ψ : Nat) : LFCtx := ⟨.cvar ψ, []⟩

/-- Extend an LF context with a new binding at LF index `0`. -/
@[expose] def LFCtx.cons (e : LFEntry) (Ψ : LFCtx) : LFCtx := ⟨Ψ.base, e :: Ψ.entries⟩

/-- Erase an LF context `Ψ` to `Ψ̂`. -/
@[expose] def LFCtx.eraseCtx (Ψ : LFCtx) : ErasedCtx := ⟨Ψ.base, Ψ.entries.length⟩

/-- List of simple type skeletons of explicit entries in `Ψ`, head = index `0`. -/
@[expose] def LFCtx.skels (Ψ : LFCtx) : List SimpleTy :=
  Ψ.entries.map fun e ↦ e.ty.erase

/-- Context schema element `∃ (x⃗:Aₒ). A` (`main.tex:484, 495-497`).
`existentials` lists `Aₒ` outermost-first, and `body` is scoped under all
`existentials.length` existential variables. -/
@[ext] structure SchemaElem where
  /-- Existentially quantified parameter types `Aₒ`. -/
  existentials : List LFType
  /-- Main LF type `A` of the schema element. -/
  body : LFType
  deriving DecidableEq, Repr

/-- Context schema `G ::= ∃ (x⃗:Aₒ). A | G + ∃ (x⃗:Aₒ). A` (`main.tex:484`). -/
abbrev ContextSchema := List SchemaElem

/-- Meta-types `U ::= (Ψ ⊢ P) | G` (`main.tex:486`). -/
inductive MetaType where
  /-- Contextual object meta-type `(Ψ ⊢ P)`. -/
  | ctxObj (Φ : LFCtx) (P : Atom) : MetaType
  /-- Context schema meta-type `G`. -/
  | schema (G : ContextSchema) : MetaType
  deriving DecidableEq, Repr

/-- Meta-terms `C ::= (Ψ̂ ⊢ R) | Ψ` (`main.tex:484`). -/
inductive MetaTerm where
  /-- Contextual LF object `(Ψ̂ ⊢ R)`. -/
  | ctxObj (Ψhat : ErasedCtx) (r : Neutral) : MetaTerm
  /-- First-class LF context `Ψ`. -/
  | ctx (Ψ : LFCtx) : MetaTerm
  deriving DecidableEq, Repr

/-- Meta-contexts `Δ ::= · | Δ, X:U`, stored newest-first (head = meta index `0`). -/
abbrev MetaCtx := List MetaType

/-- Computation-level types `τ ::= ⌈Ψ ⊢ P⌉ | τ₁ → τ₂ | Π^□ X:U. τ` (`main.tex:524`). -/
inductive CompType where
  /-- Atomic modal box type `⌈Ψ ⊢ P⌉`. -/
  | box (Ψ : LFCtx) (P : Atom) : CompType
  /-- Computation-level function type `τ₁ → τ₂`. -/
  | arr (dom cod : CompType) : CompType
  /-- Universal quantification over meta-objects `Π^□ X:U. τ` (binds meta index `0` in `cod`). -/
  | piBox (U : MetaType) (cod : CompType) : CompType
  deriving DecidableEq, Repr

/-- Test whether a computation type is an atomic box type `⌈Ψ ⊢ P⌉`. -/
@[expose] def CompType.isBox : CompType → Bool
  | .box _ _ => true
  | .arr _ _ => false
  | .piBox _ _ => false

/-- Computation-level expressions `E` (`main.tex:526-533`). -/
inductive CompExpr where
  /-- Computation variable `y` (de Bruijn index into `Γ`). -/
  | var (y : Nat) : CompExpr
  /-- Boxed contextual object `box (Ψ̂ ⊢ R)`. -/
  | box (Ψhat : ErasedCtx) (r : Neutral) : CompExpr
  /-- Unboxing `let box X = E₁ in E₂` (binds meta index `0` in `E₂`). -/
  | letBox (e₁ e₂ : CompExpr) : CompExpr
  /-- Computation function `fn y. E` (binds computation index `0` in `E`). -/
  | fn (body : CompExpr) : CompExpr
  /-- Computation application `E₁ E₂`. -/
  | app (e₁ e₂ : CompExpr) : CompExpr
  /-- Meta-abstraction `λ^□ X. E` (binds meta index `0` in `E`). -/
  | mlam (body : CompExpr) : CompExpr
  /-- Meta-application `E (C)`. -/
  | mapp (e : CompExpr) (C : MetaTerm) : CompExpr
  deriving DecidableEq, Repr

/-- Computation-level contexts `Γ ::= · | Γ, y:τ`, stored newest-first (head = index `0`). -/
abbrev CompCtx := List CompType

/-- Global LF signature `Σ` providing type-family argument skeletons and term-constant types. -/
@[ext] structure Signature where
  /-- Simple type skeletons of the term arguments expected by each type constant `a`. -/
  atomArity : Nat → List SimpleTy
  /-- LF type assigned to each global term constant `c ∈ Σ` (if declared). -/
  constTy : Nat → Option LFType

/-- Empty global signature with no term constants and 0-ary atomic type families. -/
@[expose] def Signature.empty : Signature where
  atomArity _ := []
  constTy _ := none

/-! ## Renaming Operations (LF Variables and Meta-Variables) -/

/-- Lift a de Bruijn renaming `ρ : Nat → Nat` under one binder. -/
@[expose] def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

/-- Iterate `liftRen` `k` times to pass under `k` binders. -/
@[expose] def liftRenN : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, ρ => ρ
  | k + 1, ρ => liftRen (liftRenN k ρ)

@[simp] theorem liftRen_id : liftRen id = id := by
  funext n
  cases n <;> rfl

@[simp] theorem liftRen_comp (ρ₁ ρ₂ : Nat → Nat) :
    liftRen (ρ₁ ∘ ρ₂) = liftRen ρ₁ ∘ liftRen ρ₂ := by
  funext n
  cases n <;> rfl

@[simp] theorem liftRenN_id (k : Nat) : liftRenN k id = id := by
  induction k with
  | zero => rfl
  | succ k ih => simp [liftRenN, ih]

@[simp] theorem liftRenN_comp (k : Nat) (ρ₁ ρ₂ : Nat → Nat) :
    liftRenN k (ρ₁ ∘ ρ₂) = liftRenN k ρ₁ ∘ liftRenN k ρ₂ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [liftRenN, ih]

theorem liftRen_succ_comp (ρ : Nat → Nat) :
    liftRen ρ ∘ Nat.succ = Nat.succ ∘ ρ := by
  funext n
  rfl

theorem liftRen_shift (k : Nat) (ρ : Nat → Nat) :
    liftRenN k ρ ∘ (· + k) = (· + k) ∘ ρ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    change liftRen (liftRenN k ρ) (n + k + 1) = ρ n + k + 1
    have h := congrFun ih n
    simp only [Function.comp_apply] at h
    simp [liftRen, h]

mutual
  /-- Apply an LF variable renaming `ρ` to a neutral term. -/
  @[expose] def renLFNeut (ρ : Nat → Nat) : Neutral → Neutral
    | .var i => .var (ρ i)
    | .const c => .const c
    | .app r n => .app (renLFNeut ρ r) (renLFNorm ρ n)
    | .mvar u σ => .mvar u (renLFSubst ρ σ)

  /-- Apply an LF variable renaming `ρ` to a normal term. -/
  @[expose] def renLFNorm (ρ : Nat → Nat) : Normal → Normal
    | .neut r => .neut (renLFNeut ρ r)
    | .lam body => .lam (renLFNorm (liftRen ρ) body)

  /-- Apply an LF variable renaming `ρ` to an LF substitution. -/
  @[expose] def renLFSubst (ρ : Nat → Nat) : LFSubst → LFSubst
    | .empty => .empty
    | .wk ψ => .wk ψ
    | .snoc σ m => .snoc (renLFSubst ρ σ) (renLFNorm ρ m)
end

/-- Apply an LF variable renaming `ρ` to an atomic LF type. -/
@[expose] def renLFAtom (ρ : Nat → Nat) (P : Atom) : Atom :=
  ⟨P.head, P.args.map (renLFNorm ρ)⟩

/-- Apply an LF variable renaming `ρ` to an LF type. -/
@[expose] def renLFType (ρ : Nat → Nat) : LFType → LFType
  | .atom P => .atom (renLFAtom ρ P)
  | .imp a b => .imp (renLFType ρ a) (renLFType ρ b)
  | .pi a b => .pi (renLFType ρ a) (renLFType (liftRen ρ) b)

/-- Apply an LF variable renaming `ρ` to an LF context entry. -/
@[expose] def renLFEntry (ρ : Nat → Nat) (e : LFEntry) : LFEntry :=
  ⟨e.kind, renLFType ρ e.ty⟩

/-- Shift all free LF variables in a neutral term up by `k`. -/
@[expose] def shiftLFNeut (k : Nat) : Neutral → Neutral := renLFNeut (· + k)

/-- Shift all free LF variables in a normal term up by `k`. -/
@[expose] def shiftLFNorm (k : Nat) : Normal → Normal := renLFNorm (· + k)

/-- Shift all free LF variables in an LF substitution up by `k`. -/
@[expose] def shiftLFSubst (k : Nat) : LFSubst → LFSubst := renLFSubst (· + k)

/-- Shift all free LF variables in an atomic type up by `k`. -/
@[expose] def shiftLFAtom (k : Nat) : Atom → Atom := renLFAtom (· + k)

/-- Shift all free LF variables in an LF type up by `k`. -/
@[expose] def shiftLFType (k : Nat) : LFType → LFType := renLFType (· + k)

/-- Look up LF de Bruijn index `i` in `Ψ`, shifting its type into the full scope of `Ψ`. -/
@[expose] def LFCtx.lookup (Ψ : LFCtx) (i : Nat) : Option LFEntry :=
  (Ψ.entries[i]?).map fun e ↦ ⟨e.kind, shiftLFType (i + 1) e.ty⟩

/-- Apply a meta/context variable renaming `μ` to an LF context base. -/
@[expose] def renMetaLFBase (μ : Nat → Nat) : LFBase → LFBase
  | .empty => .empty
  | .cvar ψ => .cvar (μ ψ)

/-- Apply a meta/context variable renaming `μ` to an erased LF context. -/
@[expose] def renMetaErasedCtx (μ : Nat → Nat) (Ψhat : ErasedCtx) : ErasedCtx :=
  ⟨renMetaLFBase μ Ψhat.base, Ψhat.len⟩

mutual
  /-- Apply a meta/context variable renaming `μ` to a neutral term. -/
  @[expose] def renMetaNeut (μ : Nat → Nat) : Neutral → Neutral
    | .var i => .var i
    | .const c => .const c
    | .app r n => .app (renMetaNeut μ r) (renMetaNorm μ n)
    | .mvar u σ => .mvar (μ u) (renMetaSubst μ σ)

  /-- Apply a meta/context variable renaming `μ` to a normal term. -/
  @[expose] def renMetaNorm (μ : Nat → Nat) : Normal → Normal
    | .neut r => .neut (renMetaNeut μ r)
    | .lam body => .lam (renMetaNorm μ body)

  /-- Apply a meta/context variable renaming `μ` to an LF substitution. -/
  @[expose] def renMetaSubst (μ : Nat → Nat) : LFSubst → LFSubst
    | .empty => .empty
    | .wk ψ => .wk (μ ψ)
    | .snoc σ m => .snoc (renMetaSubst μ σ) (renMetaNorm μ m)
end

/-- Apply a meta/context variable renaming `μ` to an atomic LF type. -/
@[expose] def renMetaAtom (μ : Nat → Nat) (P : Atom) : Atom :=
  ⟨P.head, P.args.map (renMetaNorm μ)⟩

/-- Apply a meta/context variable renaming `μ` to an LF type. -/
@[expose] def renMetaLFType (μ : Nat → Nat) : LFType → LFType
  | .atom P => .atom (renMetaAtom μ P)
  | .imp a b => .imp (renMetaLFType μ a) (renMetaLFType μ b)
  | .pi a b => .pi (renMetaLFType μ a) (renMetaLFType μ b)

/-- Apply a meta/context variable renaming `μ` to an LF context entry. -/
@[expose] def renMetaLFEntry (μ : Nat → Nat) (e : LFEntry) : LFEntry :=
  ⟨e.kind, renMetaLFType μ e.ty⟩

/-- Apply a meta/context variable renaming `μ` to an LF context. -/
@[expose] def renMetaLFCtx (μ : Nat → Nat) (Ψ : LFCtx) : LFCtx :=
  ⟨renMetaLFBase μ Ψ.base, Ψ.entries.map (renMetaLFEntry μ)⟩

/-- Apply a meta/context variable renaming `μ` to a context schema element. -/
@[expose] def renMetaSchemaElem (μ : Nat → Nat) (se : SchemaElem) : SchemaElem :=
  ⟨se.existentials.map (renMetaLFType μ), renMetaLFType μ se.body⟩

/-- Apply a meta/context variable renaming `μ` to a context schema. -/
@[expose] def renMetaSchema (μ : Nat → Nat) (G : ContextSchema) : ContextSchema :=
  G.map (renMetaSchemaElem μ)

/-- Apply a meta/context variable renaming `μ` to a meta-type. -/
@[expose] def renMetaType (μ : Nat → Nat) : MetaType → MetaType
  | .ctxObj Φ P => .ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ P)
  | .schema G => .schema (renMetaSchema μ G)

/-- Apply a meta/context variable renaming `μ` to a meta-term. -/
@[expose] def renMetaTerm (μ : Nat → Nat) : MetaTerm → MetaTerm
  | .ctxObj Ψhat r => .ctxObj (renMetaErasedCtx μ Ψhat) (renMetaNeut μ r)
  | .ctx Ψ => .ctx (renMetaLFCtx μ Ψ)

/-- Apply a meta/context variable renaming `μ` to a computation type. -/
@[expose] def renMetaCompType (μ : Nat → Nat) : CompType → CompType
  | .box Ψ P => .box (renMetaLFCtx μ Ψ) (renMetaAtom μ P)
  | .arr τ₁ τ₂ => .arr (renMetaCompType μ τ₁) (renMetaCompType μ τ₂)
  | .piBox U τ => .piBox (renMetaType μ U) (renMetaCompType (liftRen μ) τ)

/-- Apply a meta/context variable renaming `μ` to a computation context. -/
@[expose] def renMetaCompCtx (μ : Nat → Nat) (Γ : CompCtx) : CompCtx :=
  Γ.map (renMetaCompType μ)

/-- Shift all free meta/context variables in a meta-type up by `k`. -/
@[expose] def shiftMetaType (k : Nat) : MetaType → MetaType := renMetaType (· + k)

/-- Shift all free meta/context variables in a computation type up by `k`. -/
@[expose] def shiftMetaCompType (k : Nat) : CompType → CompType := renMetaCompType (· + k)

/-- Shift all free meta/context variables in a computation context up by `k`. -/
@[expose] def shiftMetaCompCtx (k : Nat) : CompCtx → CompCtx := renMetaCompCtx (· + k)

/-- Look up meta-variable index `k` in `Δ`, shifting its meta-type into the full scope of `Δ`. -/
@[expose] def MetaCtx.lookup (Δ : MetaCtx) (k : Nat) : Option MetaType :=
  (Δ[k]?).map (shiftMetaType (k + 1))

/-! ## Renaming Algebra -/

mutual
  /-- LF renaming by `id` is the identity on neutral terms. -/
  @[simp] theorem renLFNeut_id : ∀ r : Neutral, renLFNeut id r = r
    | .var _ => rfl
    | .const _ => rfl
    | .app r n => by simp [renLFNeut, renLFNeut_id r, renLFNorm_id n]
    | .mvar _ σ => by simp [renLFNeut, renLFSubst_id σ]

  /-- LF renaming by `id` is the identity on normal terms. -/
  @[simp] theorem renLFNorm_id : ∀ m : Normal, renLFNorm id m = m
    | .neut r => by simp [renLFNorm, renLFNeut_id r]
    | .lam body => by simp [renLFNorm, renLFNorm_id body]

  /-- LF renaming by `id` is the identity on LF substitutions. -/
  @[simp] theorem renLFSubst_id : ∀ σ : LFSubst, renLFSubst id σ = σ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by simp [renLFSubst, renLFSubst_id σ, renLFNorm_id m]
end

/-- LF renaming by `id` is the identity on atomic types. -/
@[simp] theorem renLFAtom_id (P : Atom) : renLFAtom id P = P := by
  cases P with
  | mk h args =>
    simp only [renLFAtom]
    congr 1
    induction args with
    | nil => rfl
    | cons m ms ih => simp [ih]

/-- LF renaming by `id` is the identity on LF types. -/
@[simp] theorem renLFType_id : ∀ A : LFType, renLFType id A = A
  | .atom P => by simp [renLFType]
  | .imp a b => by simp [renLFType, renLFType_id a, renLFType_id b]
  | .pi a b => by simp [renLFType, renLFType_id a, renLFType_id b]

mutual
  /-- Composition law for LF renamings on neutral terms. -/
  theorem renLFNeut_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ r : Neutral, renLFNeut ρ₁ (renLFNeut ρ₂ r) = renLFNeut (ρ₁ ∘ ρ₂) r
    | .var _ => rfl
    | .const _ => rfl
    | .app r n => by simp [renLFNeut, renLFNeut_comp ρ₁ ρ₂ r, renLFNorm_comp ρ₁ ρ₂ n]
    | .mvar _ σ => by simp [renLFNeut, renLFSubst_comp ρ₁ ρ₂ σ]

  /-- Composition law for LF renamings on normal terms. -/
  theorem renLFNorm_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ m : Normal, renLFNorm ρ₁ (renLFNorm ρ₂ m) = renLFNorm (ρ₁ ∘ ρ₂) m
    | .neut r => by simp [renLFNorm, renLFNeut_comp ρ₁ ρ₂ r]
    | .lam body => by simp [renLFNorm, renLFNorm_comp (liftRen ρ₁) (liftRen ρ₂) body]

  /-- Composition law for LF renamings on LF substitutions. -/
  theorem renLFSubst_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ σ : LFSubst, renLFSubst ρ₁ (renLFSubst ρ₂ σ) = renLFSubst (ρ₁ ∘ ρ₂) σ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by simp [renLFSubst, renLFSubst_comp ρ₁ ρ₂ σ, renLFNorm_comp ρ₁ ρ₂ m]
end

/-- Composition law for LF renamings on atomic types. -/
theorem renLFAtom_comp (ρ₁ ρ₂ : Nat → Nat) (P : Atom) :
    renLFAtom ρ₁ (renLFAtom ρ₂ P) = renLFAtom (ρ₁ ∘ ρ₂) P := by
  cases P with
  | mk h args =>
    simp only [renLFAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renLFNorm_comp ρ₁ ρ₂ m

/-- Composition law for LF renamings on LF types. -/
theorem renLFType_comp (ρ₁ ρ₂ : Nat → Nat) :
    ∀ A : LFType, renLFType ρ₁ (renLFType ρ₂ A) = renLFType (ρ₁ ∘ ρ₂) A
  | .atom P => by simp [renLFType, renLFAtom_comp]
  | .imp a b => by simp [renLFType, renLFType_comp ρ₁ ρ₂ a, renLFType_comp ρ₁ ρ₂ b]
  | .pi a b => by
      simp [renLFType, renLFType_comp ρ₁ ρ₂ a, renLFType_comp (liftRen ρ₁) (liftRen ρ₂) b]

/-- LF renamings preserve simple type skeletons. -/
@[simp] theorem renLFType_erase (ρ : Nat → Nat) :
    ∀ A : LFType, (renLFType ρ A).erase = A.erase
  | .atom _ => rfl
  | .imp a b => by simp [renLFType, LFType.erase, renLFType_erase ρ a, renLFType_erase ρ b]
  | .pi a b => by
      simp [renLFType, LFType.erase, renLFType_erase ρ a, renLFType_erase (liftRen ρ) b]

@[simp] theorem shiftLFType_erase (k : Nat) (A : LFType) :
    (shiftLFType k A).erase = A.erase :=
  renLFType_erase (· + k) A

/-- Meta renaming by `id` is the identity on LF context bases. -/
@[simp] theorem renMetaLFBase_id : ∀ b : LFBase, renMetaLFBase id b = b
  | .empty => rfl
  | .cvar _ => rfl

/-- Composition law for meta renamings on LF context bases. -/
theorem renMetaLFBase_comp (μ₁ μ₂ : Nat → Nat) :
    ∀ b : LFBase, renMetaLFBase μ₁ (renMetaLFBase μ₂ b) = renMetaLFBase (μ₁ ∘ μ₂) b
  | .empty => rfl
  | .cvar _ => rfl

mutual
  /-- Meta renaming by `id` is the identity on neutral terms. -/
  @[simp] theorem renMetaNeut_id : ∀ r : Neutral, renMetaNeut id r = r
    | .var _ => rfl
    | .const _ => rfl
    | .app r n => by simp [renMetaNeut, renMetaNeut_id r, renMetaNorm_id n]
    | .mvar _ σ => by simp [renMetaNeut, renMetaSubst_id σ]

  /-- Meta renaming by `id` is the identity on normal terms. -/
  @[simp] theorem renMetaNorm_id : ∀ m : Normal, renMetaNorm id m = m
    | .neut r => by simp [renMetaNorm, renMetaNeut_id r]
    | .lam body => by simp [renMetaNorm, renMetaNorm_id body]

  /-- Meta renaming by `id` is the identity on LF substitutions. -/
  @[simp] theorem renMetaSubst_id : ∀ σ : LFSubst, renMetaSubst id σ = σ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by simp [renMetaSubst, renMetaSubst_id σ, renMetaNorm_id m]
end

/-- Meta renaming by `id` is the identity on atomic types. -/
@[simp] theorem renMetaAtom_id (P : Atom) : renMetaAtom id P = P := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom]
    congr 1
    induction args with
    | nil => rfl
    | cons m ms ih => simp [ih]

/-- Meta renaming by `id` is the identity on LF types. -/
@[simp] theorem renMetaLFType_id : ∀ A : LFType, renMetaLFType id A = A
  | .atom P => by simp [renMetaLFType]
  | .imp a b => by simp [renMetaLFType, renMetaLFType_id a, renMetaLFType_id b]
  | .pi a b => by simp [renMetaLFType, renMetaLFType_id a, renMetaLFType_id b]

/-- Meta renaming by `id` is the identity on LF contexts. -/
@[simp] theorem renMetaLFCtx_id (Ψ : LFCtx) : renMetaLFCtx id Ψ = Ψ := by
  cases Ψ with
  | mk b es =>
    simp only [renMetaLFCtx, renMetaLFBase_id]
    congr 1
    induction es with
    | nil => rfl
    | cons e es ih =>
      cases e
      simp [renMetaLFEntry, ih]

/-- Meta renaming by `id` is the identity on context schemas. -/
@[simp] theorem renMetaSchema_id (G : ContextSchema) : renMetaSchema id G = G := by
  induction G with
  | nil => rfl
  | cons se G ih =>
    cases se with
    | mk exts body =>
      simp only [renMetaSchema, List.map_cons, renMetaSchemaElem, renMetaLFType_id]
      congr 1
      congr 1
      induction exts with
      | nil => rfl
      | cons a as iha => simp [iha]

/-- Meta renaming by `id` is the identity on meta-types. -/
@[simp] theorem renMetaType_id : ∀ U : MetaType, renMetaType id U = U
  | .ctxObj Φ P => by simp [renMetaType]
  | .schema G => by simp [renMetaType]

/-- Meta renaming by `id` is the identity on computation types. -/
@[simp] theorem renMetaCompType_id : ∀ τ : CompType, renMetaCompType id τ = τ
  | .box Ψ P => by simp [renMetaCompType]
  | .arr τ₁ τ₂ => by simp [renMetaCompType, renMetaCompType_id τ₁, renMetaCompType_id τ₂]
  | .piBox U τ => by simp [renMetaCompType, renMetaCompType_id τ]

mutual
  /-- Composition law for meta renamings on neutral terms. -/
  theorem renMetaNeut_comp (μ₁ μ₂ : Nat → Nat) :
      ∀ r : Neutral, renMetaNeut μ₁ (renMetaNeut μ₂ r) = renMetaNeut (μ₁ ∘ μ₂) r
    | .var _ => rfl
    | .const _ => rfl
    | .app r n => by simp [renMetaNeut, renMetaNeut_comp μ₁ μ₂ r, renMetaNorm_comp μ₁ μ₂ n]
    | .mvar _ σ => by simp [renMetaNeut, renMetaSubst_comp μ₁ μ₂ σ]

  /-- Composition law for meta renamings on normal terms. -/
  theorem renMetaNorm_comp (μ₁ μ₂ : Nat → Nat) :
      ∀ m : Normal, renMetaNorm μ₁ (renMetaNorm μ₂ m) = renMetaNorm (μ₁ ∘ μ₂) m
    | .neut r => by simp [renMetaNorm, renMetaNeut_comp μ₁ μ₂ r]
    | .lam body => by simp [renMetaNorm, renMetaNorm_comp μ₁ μ₂ body]

  /-- Composition law for meta renamings on LF substitutions. -/
  theorem renMetaSubst_comp (μ₁ μ₂ : Nat → Nat) :
      ∀ σ : LFSubst, renMetaSubst μ₁ (renMetaSubst μ₂ σ) = renMetaSubst (μ₁ ∘ μ₂) σ
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by simp [renMetaSubst, renMetaSubst_comp μ₁ μ₂ σ, renMetaNorm_comp μ₁ μ₂ m]
end

/-- Composition law for meta renamings on atomic types. -/
theorem renMetaAtom_comp (μ₁ μ₂ : Nat → Nat) (P : Atom) :
    renMetaAtom μ₁ (renMetaAtom μ₂ P) = renMetaAtom (μ₁ ∘ μ₂) P := by
  cases P with
  | mk h args =>
    simp only [renMetaAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renMetaNorm_comp μ₁ μ₂ m

/-- Composition law for meta renamings on LF types. -/
theorem renMetaLFType_comp (μ₁ μ₂ : Nat → Nat) :
    ∀ A : LFType, renMetaLFType μ₁ (renMetaLFType μ₂ A) = renMetaLFType (μ₁ ∘ μ₂) A
  | .atom P => by simp [renMetaLFType, renMetaAtom_comp]
  | .imp a b => by simp [renMetaLFType, renMetaLFType_comp μ₁ μ₂ a, renMetaLFType_comp μ₁ μ₂ b]
  | .pi a b => by simp [renMetaLFType, renMetaLFType_comp μ₁ μ₂ a, renMetaLFType_comp μ₁ μ₂ b]

/-- Composition law for meta renamings on LF contexts. -/
theorem renMetaLFCtx_comp (μ₁ μ₂ : Nat → Nat) (Ψ : LFCtx) :
    renMetaLFCtx μ₁ (renMetaLFCtx μ₂ Ψ) = renMetaLFCtx (μ₁ ∘ μ₂) Ψ := by
  cases Ψ with
  | mk b es =>
    simp only [renMetaLFCtx, renMetaLFBase_comp, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    cases e
    simp [renMetaLFEntry, renMetaLFType_comp]

/-- Composition law for meta renamings on context schemas. -/
theorem renMetaSchema_comp (μ₁ μ₂ : Nat → Nat) (G : ContextSchema) :
    renMetaSchema μ₁ (renMetaSchema μ₂ G) = renMetaSchema (μ₁ ∘ μ₂) G := by
  simp only [renMetaSchema, List.map_map]
  apply List.map_congr_left
  intro se _
  cases se with
  | mk exts body =>
    simp only [Function.comp_apply, renMetaSchemaElem, List.map_map, renMetaLFType_comp]
    congr 1
    apply List.map_congr_left
    intro a _
    exact renMetaLFType_comp μ₁ μ₂ a

/-- Composition law for meta renamings on meta-types. -/
theorem renMetaType_comp (μ₁ μ₂ : Nat → Nat) :
    ∀ U : MetaType, renMetaType μ₁ (renMetaType μ₂ U) = renMetaType (μ₁ ∘ μ₂) U
  | .ctxObj Φ P => by simp [renMetaType, renMetaLFCtx_comp, renMetaAtom_comp]
  | .schema G => by simp [renMetaType, renMetaSchema_comp]

/-- Composition law for meta renamings on computation types. -/
theorem renMetaCompType_comp (μ₁ μ₂ : Nat → Nat) :
    ∀ τ : CompType, renMetaCompType μ₁ (renMetaCompType μ₂ τ) = renMetaCompType (μ₁ ∘ μ₂) τ
  | .box Ψ P => by simp [renMetaCompType, renMetaLFCtx_comp, renMetaAtom_comp]
  | .arr τ₁ τ₂ => by
      simp [renMetaCompType, renMetaCompType_comp μ₁ μ₂ τ₁, renMetaCompType_comp μ₁ μ₂ τ₂]
  | .piBox U τ => by
      simp [renMetaCompType, renMetaType_comp, renMetaCompType_comp (liftRen μ₁) (liftRen μ₂) τ]

/-- Composition law for meta renamings on computation contexts. -/
theorem renMetaCompCtx_comp (μ₁ μ₂ : Nat → Nat) (Γ : CompCtx) :
    renMetaCompCtx μ₁ (renMetaCompCtx μ₂ Γ) = renMetaCompCtx (μ₁ ∘ μ₂) Γ := by
  simp only [renMetaCompCtx, List.map_map]
  apply List.map_congr_left
  intro τ _
  exact renMetaCompType_comp μ₁ μ₂ τ

/-- Meta renamings preserve simple type skeletons. -/
@[simp] theorem renMetaLFType_erase (μ : Nat → Nat) :
    ∀ A : LFType, (renMetaLFType μ A).erase = A.erase
  | .atom _ => rfl
  | .imp a b => by
      simp [renMetaLFType, LFType.erase, renMetaLFType_erase μ a, renMetaLFType_erase μ b]
  | .pi a b => by
      simp [renMetaLFType, LFType.erase, renMetaLFType_erase μ a, renMetaLFType_erase μ b]

/-- Meta renamings preserve LF context simple-type skeletons. -/
@[simp] theorem renMetaLFCtx_skels (μ : Nat → Nat) (Ψ : LFCtx) :
    (renMetaLFCtx μ Ψ).skels = Ψ.skels := by
  cases Ψ with
  | mk b es =>
    simp only [LFCtx.skels, renMetaLFCtx, List.map_map]
    apply List.map_congr_left
    intro e _
    simp [renMetaLFEntry]

/-- Meta renamings commute with LF context erasure. -/
@[simp] theorem renMetaLFCtx_eraseCtx (μ : Nat → Nat) (Ψ : LFCtx) :
    (renMetaLFCtx μ Ψ).eraseCtx = renMetaErasedCtx μ Ψ.eraseCtx := by
  cases Ψ with
  | mk b es => simp [LFCtx.eraseCtx, renMetaLFCtx, renMetaErasedCtx]

/-- Meta renamings preserve `isBox`. -/
@[simp] theorem renMetaCompType_isBox (μ : Nat → Nat) :
    ∀ τ : CompType, (renMetaCompType μ τ).isBox = τ.isBox
  | .box _ _ => rfl
  | .arr _ _ => rfl
  | .piBox _ _ => rfl

mutual
  /-- LF renamings and meta renamings commute on neutral terms. -/
  theorem renLFNeut_renMetaNeut (ρ μ : Nat → Nat) :
      ∀ r : Neutral, renLFNeut ρ (renMetaNeut μ r) = renMetaNeut μ (renLFNeut ρ r)
    | .var _ => rfl
    | .const _ => rfl
    | .app r n => by
        simp [renLFNeut, renMetaNeut, renLFNeut_renMetaNeut ρ μ r, renLFNorm_renMetaNorm ρ μ n]
    | .mvar _ σ => by simp [renLFNeut, renMetaNeut, renLFSubst_renMetaSubst ρ μ σ]

  /-- LF renamings and meta renamings commute on normal terms. -/
  theorem renLFNorm_renMetaNorm (ρ μ : Nat → Nat) :
      ∀ m : Normal, renLFNorm ρ (renMetaNorm μ m) = renMetaNorm μ (renLFNorm ρ m)
    | .neut r => by simp [renLFNorm, renMetaNorm, renLFNeut_renMetaNeut ρ μ r]
    | .lam body => by simp [renLFNorm, renMetaNorm, renLFNorm_renMetaNorm (liftRen ρ) μ body]

  /-- LF renamings and meta renamings commute on LF substitutions. -/
  theorem renLFSubst_renMetaSubst (ρ μ : Nat → Nat) :
      ∀ σ : LFSubst, renLFSubst ρ (renMetaSubst μ σ) = renMetaSubst μ (renLFSubst ρ σ)
    | .empty => rfl
    | .wk _ => rfl
    | .snoc σ m => by
        simp [renLFSubst, renMetaSubst, renLFSubst_renMetaSubst ρ μ σ, renLFNorm_renMetaNorm ρ μ m]
end

/-- LF renamings and meta renamings commute on atomic types. -/
theorem renLFAtom_renMetaAtom (ρ μ : Nat → Nat) (P : Atom) :
    renLFAtom ρ (renMetaAtom μ P) = renMetaAtom μ (renLFAtom ρ P) := by
  cases P with
  | mk h args =>
    simp only [renLFAtom, renMetaAtom, List.map_map]
    congr 1
    apply List.map_congr_left
    intro m _
    exact renLFNorm_renMetaNorm ρ μ m

/-- LF renamings and meta renamings commute on LF types. -/
theorem renLFType_renMetaLFType (ρ μ : Nat → Nat) :
    ∀ A : LFType, renLFType ρ (renMetaLFType μ A) = renMetaLFType μ (renLFType ρ A)
  | .atom P => by simp [renLFType, renMetaLFType, renLFAtom_renMetaAtom]
  | .imp a b => by
      simp [renLFType, renMetaLFType, renLFType_renMetaLFType ρ μ a, renLFType_renMetaLFType ρ μ b]
  | .pi a b => by
      simp [renLFType, renMetaLFType, renLFType_renMetaLFType ρ μ a,
        renLFType_renMetaLFType (liftRen ρ) μ b]

/-! ## Context Lookup and Context Morphisms (`LFRen`, `MetaRen`) -/

theorem LFCtx.lookup_cons_zero (e : LFEntry) (Ψ : LFCtx) :
    (Ψ.cons e).lookup 0 = some ⟨e.kind, shiftLFType 1 e.ty⟩ := rfl

/-- Lookup at index `i + 1` in `Ψ.cons e` shifts the lookup in `Ψ` by `1`. -/
theorem LFCtx.lookup_cons_succ (e : LFEntry) (Ψ : LFCtx) (i : Nat) :
    (Ψ.cons e).lookup (i + 1) =
      (Ψ.lookup i).map fun e' ↦ ⟨e'.kind, shiftLFType 1 e'.ty⟩ := by
  simp only [LFCtx.lookup, LFCtx.cons, List.getElem?_cons_succ, Option.map_map]
  cases Ψ.entries[i]? with
  | none => rfl
  | some e' =>
    simp only [Option.map_some, Function.comp_apply, shiftLFType]
    congr 2
    rw [renLFType_comp]
    have hfun : (· + (i + 1 + 1)) = (· + 1) ∘ (· + (i + 1)) := by
      funext n; simp only [Function.comp_apply]; omega
    rw [hfun]

/-- Lookup commutes with meta-renaming of an LF context. -/
theorem LFCtx.lookup_renMeta (μ : Nat → Nat) (Ψ : LFCtx) (i : Nat) :
    (renMetaLFCtx μ Ψ).lookup i = (Ψ.lookup i).map (renMetaLFEntry μ) := by
  simp only [LFCtx.lookup, renMetaLFCtx, List.getElem?_map, Option.map_map]
  cases Ψ.entries[i]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Function.comp_apply, renMetaLFEntry, shiftLFType]
    congr 2
    exact renLFType_renMetaLFType (· + (i + 1)) μ e.ty

/-- Skeleton lookup agrees with LF context lookup. -/
theorem LFCtx.skels_getElem?_of_lookup {Ψ : LFCtx} {i : Nat} {e : LFEntry}
    (h : Ψ.lookup i = some e) : Ψ.skels[i]? = some e.ty.erase := by
  simp only [LFCtx.lookup] at h
  cases hget : Ψ.entries[i]? with
  | none => simp [hget] at h
  | some e' =>
    simp only [hget, Option.map_some, Option.some.injEq] at h
    subst h
    simp [LFCtx.skels, hget]

/-- Lookup at index `0` in `U :: Δ` returns `U` shifted by `1`. -/
theorem MetaCtx.lookup_cons_zero (U : MetaType) (Δ : MetaCtx) :
    MetaCtx.lookup (U :: Δ) 0 = some (shiftMetaType 1 U) := rfl

/-- Lookup at index `k + 1` in `U :: Δ` shifts the lookup in `Δ` by `1`. -/
theorem MetaCtx.lookup_cons_succ (U : MetaType) (Δ : MetaCtx) (k : Nat) :
    MetaCtx.lookup (U :: Δ) (k + 1) = (MetaCtx.lookup Δ k).map (shiftMetaType 1) := by
  simp only [MetaCtx.lookup, List.getElem?_cons_succ, Option.map_map]
  cases Δ[k]? with
  | none => rfl
  | some U' =>
    simp only [Option.map_some, Function.comp_apply, shiftMetaType]
    congr 1
    rw [renMetaType_comp]
    have hfun : (· + (k + 1 + 1)) = (· + 1) ∘ (· + (k + 1)) := by
      funext n; simp only [Function.comp_apply]; omega
    rw [hfun]

/-- LF context renaming morphism `ρ : Ψ₁ → Ψ₂` preserving context base, binding kinds,
and renamed types. Unifies LF weakening, exchange, and contraction. -/
structure LFRen (ρ : Nat → Nat) (Ψ₁ Ψ₂ : LFCtx) : Prop where
  /-- Context variable bases are preserved by LF renamings. -/
  map_base : ∀ ψ, Ψ₁.base = .cvar ψ → Ψ₂.base = .cvar ψ
  /-- Every variable binding in `Ψ₁` maps to the renamed binding in `Ψ₂`. -/
  map_lookup : ∀ i e, Ψ₁.lookup i = some e → Ψ₂.lookup (ρ i) = some (renLFEntry ρ e)

/-- Identity LF context renaming. -/
theorem LFRen.id (Ψ : LFCtx) : LFRen _root_.id Ψ Ψ := by
  refine ⟨fun _ h ↦ h, fun i e h ↦ ?_⟩
  simp [renLFEntry, h]

/-- Composition of LF context renamings. -/
theorem LFRen.comp {ρ₁ ρ₂ : Nat → Nat} {Ψ₁ Ψ₂ Ψ₃ : LFCtx}
    (h₁ : LFRen ρ₁ Ψ₂ Ψ₃) (h₂ : LFRen ρ₂ Ψ₁ Ψ₂) : LFRen (ρ₁ ∘ ρ₂) Ψ₁ Ψ₃ := by
  refine ⟨fun ψ h ↦ h₁.map_base ψ (h₂.map_base ψ h), fun i e h ↦ ?_⟩
  have h' := h₁.map_lookup (ρ₂ i) (renLFEntry ρ₂ e) (h₂.map_lookup i e h)
  simpa [renLFEntry, renLFType_comp] using h'

/-- Weakening LF context `Ψ` with one binding `e`. -/
theorem LFRen.weaken (e : LFEntry) (Ψ : LFCtx) : LFRen Nat.succ Ψ (Ψ.cons e) := by
  refine ⟨fun _ h ↦ h, fun i e' h ↦ ?_⟩
  rw [LFCtx.lookup_cons_succ, h]
  rfl

/-- Lift an LF context renaming under one new binding. -/
theorem LFRen.lift {ρ : Nat → Nat} {Ψ₁ Ψ₂ : LFCtx} (hρ : LFRen ρ Ψ₁ Ψ₂) (e : LFEntry) :
    LFRen (liftRen ρ) (Ψ₁.cons e) (Ψ₂.cons (renLFEntry ρ e)) := by
  refine ⟨fun ψ h ↦ hρ.map_base ψ h, fun i e' h ↦ ?_⟩
  cases i with
  | zero =>
    rw [LFCtx.lookup_cons_zero] at h
    injection h with h
    subst h
    simp only [liftRen]
    rw [LFCtx.lookup_cons_zero]
    simp only [renLFEntry, shiftLFType]
    congr 2
    rw [renLFType_comp, renLFType_comp]
    rfl
  | succ i =>
    rw [LFCtx.lookup_cons_succ] at h
    cases hl : Ψ₁.lookup i with
    | none => simp [hl] at h
    | some e₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      have h₂ := hρ.map_lookup i e₀ hl
      simp only [liftRen]
      rw [LFCtx.lookup_cons_succ, h₂]
      simp only [Option.map_some, renLFEntry, shiftLFType]
      congr 2
      rw [renLFType_comp, renLFType_comp]
      rfl

/-- Contract a newly added binding `e` into an existing binding at index `j` of identical kind
and type. -/
theorem LFRen.contract {Ψ : LFCtx} {j : Nat} {e : LFEntry} (hj : Ψ.lookup j = some e) :
    LFRen (fun | 0 => j | i + 1 => i) (Ψ.cons e) Ψ := by
  refine ⟨fun _ h ↦ h, fun i e' h ↦ ?_⟩
  cases i with
  | zero =>
    rw [LFCtx.lookup_cons_zero] at h
    injection h with h
    subst h
    simp only [renLFEntry, shiftLFType, renLFType_comp]
    have hcomp : (fun | 0 => j | i + 1 => i) ∘ (· + 1) = _root_.id := by
      funext n; rfl
    rw [hcomp, renLFType_id]
    exact hj
  | succ i =>
    rw [LFCtx.lookup_cons_succ] at h
    cases hl : Ψ.lookup i with
    | none => simp [hl] at h
    | some e₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [renLFEntry, shiftLFType, renLFType_comp]
      have hcomp : (fun | 0 => j | i + 1 => i) ∘ (· + 1) = _root_.id := by
        funext n; rfl
      rw [hcomp, renLFType_id]

/-- Swap the two newest independent bindings in an LF context. -/
theorem LFRen.swap01 (e₁ e₂ : LFEntry) (Ψ : LFCtx) :
    LFRen (fun | 0 => 1 | 1 => 0 | i + 2 => i + 2)
      ((Ψ.cons e₁).cons (renLFEntry Nat.succ e₂))
      ((Ψ.cons e₂).cons (renLFEntry Nat.succ e₁)) := by
  refine ⟨fun _ h ↦ h, fun i e h ↦ ?_⟩
  cases i with
  | zero =>
    rw [LFCtx.lookup_cons_zero] at h
    injection h with h; subst h
    rw [LFCtx.lookup_cons_succ, LFCtx.lookup_cons_zero]
    simp only [Option.map_some, renLFEntry, shiftLFType, renLFType_comp]
    congr 2
  | succ i =>
    cases i with
    | zero =>
      rw [LFCtx.lookup_cons_succ, LFCtx.lookup_cons_zero] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [LFCtx.lookup_cons_zero]
      simp only [renLFEntry, shiftLFType, renLFType_comp]
      congr 2
    | succ i =>
      rw [LFCtx.lookup_cons_succ, LFCtx.lookup_cons_succ] at h
      cases hl : Ψ.lookup i with
      | none => simp [hl] at h
      | some e₀ =>
        simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
        rw [LFCtx.lookup_cons_succ, LFCtx.lookup_cons_succ, hl]
        simp only [Option.map_some, renLFEntry, shiftLFType, renLFType_comp]
        congr 2

/-- Meta-context renaming morphism `μ : Δ₁ → Δ₂`. Unifies meta-context weakening, exchange,
and contraction. -/
structure MetaRen (μ : Nat → Nat) (Δ₁ Δ₂ : MetaCtx) : Prop where
  /-- Every meta-assumption in `Δ₁` maps to the meta-renamed assumption in `Δ₂`. -/
  map_lookup :
    ∀ k U, MetaCtx.lookup Δ₁ k = some U → MetaCtx.lookup Δ₂ (μ k) = some (renMetaType μ U)

/-- Identity meta-context renaming. -/
theorem MetaRen.id (Δ : MetaCtx) : MetaRen _root_.id Δ Δ := ⟨fun _ _ h ↦ by simpa using h⟩

/-- Composition of meta-context renamings. -/
theorem MetaRen.comp {μ₁ μ₂ : Nat → Nat} {Δ₁ Δ₂ Δ₃ : MetaCtx}
    (h₁ : MetaRen μ₁ Δ₂ Δ₃) (h₂ : MetaRen μ₂ Δ₁ Δ₂) : MetaRen (μ₁ ∘ μ₂) Δ₁ Δ₃ := by
  refine ⟨fun k U h ↦ ?_⟩
  have h' := h₁.map_lookup (μ₂ k) (renMetaType μ₂ U) (h₂.map_lookup k U h)
  simpa [renMetaType_comp] using h'

/-- Weakening a meta-context by one meta-assumption `U`. -/
theorem MetaRen.weaken (U : MetaType) (Δ : MetaCtx) : MetaRen Nat.succ Δ (U :: Δ) := by
  refine ⟨fun k U' h ↦ ?_⟩
  rw [MetaCtx.lookup_cons_succ, h]
  rfl

/-- Lift a meta-context renaming under one new meta-assumption `U`. -/
theorem MetaRen.lift {μ : Nat → Nat} {Δ₁ Δ₂ : MetaCtx} (hμ : MetaRen μ Δ₁ Δ₂) (U : MetaType) :
    MetaRen (liftRen μ) (U :: Δ₁) (renMetaType μ U :: Δ₂) := by
  refine ⟨fun k U' h ↦ ?_⟩
  cases k with
  | zero =>
    rw [MetaCtx.lookup_cons_zero] at h
    injection h with h; subst h
    simp only [liftRen]
    rw [MetaCtx.lookup_cons_zero]
    simp only [shiftMetaType, renMetaType_comp]
    rfl
  | succ k =>
    rw [MetaCtx.lookup_cons_succ] at h
    cases hl : MetaCtx.lookup Δ₁ k with
    | none => simp [hl] at h
    | some U₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
      have h₂ := hμ.map_lookup k U₀ hl
      simp only [liftRen]
      rw [MetaCtx.lookup_cons_succ, h₂]
      simp only [Option.map_some, shiftMetaType, renMetaType_comp]
      rfl

/-- Contract a newly added meta-assumption `U` into an existing one at index `j`. -/
theorem MetaRen.contract {Δ : MetaCtx} {j : Nat} {U : MetaType}
    (hj : MetaCtx.lookup Δ j = some U) :
    MetaRen (fun | 0 => j | k + 1 => k) (U :: Δ) Δ := by
  refine ⟨fun k U' h ↦ ?_⟩
  cases k with
  | zero =>
    rw [MetaCtx.lookup_cons_zero] at h
    injection h with h; subst h
    simp only [shiftMetaType, renMetaType_comp]
    have hcomp : (fun | 0 => j | k + 1 => k) ∘ (· + 1) = _root_.id := by
      funext n; rfl
    rw [hcomp, renMetaType_id]
    exact hj
  | succ k =>
    rw [MetaCtx.lookup_cons_succ] at h
    cases hl : MetaCtx.lookup Δ k with
    | none => simp [hl] at h
    | some U₀ =>
      simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
      simp only [shiftMetaType, renMetaType_comp]
      have hcomp : (fun | 0 => j | k + 1 => k) ∘ (· + 1) = _root_.id := by
        funext n; rfl
      rw [hcomp, renMetaType_id]

/-- Swap the two newest independent meta-assumptions in a meta-context. -/
theorem MetaRen.swap01 (U₁ U₂ : MetaType) (Δ : MetaCtx) :
    MetaRen (fun | 0 => 1 | 1 => 0 | k + 2 => k + 2)
      (shiftMetaType 1 U₂ :: U₁ :: Δ) (shiftMetaType 1 U₁ :: U₂ :: Δ) := by
  refine ⟨fun k U h ↦ ?_⟩
  cases k with
  | zero =>
    rw [MetaCtx.lookup_cons_zero] at h
    injection h with h; subst h
    rw [MetaCtx.lookup_cons_succ, MetaCtx.lookup_cons_zero]
    simp only [Option.map_some, shiftMetaType, renMetaType_comp]
    rfl
  | succ k =>
    cases k with
    | zero =>
      rw [MetaCtx.lookup_cons_succ, MetaCtx.lookup_cons_zero] at h
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      rw [MetaCtx.lookup_cons_zero]
      simp only [shiftMetaType, renMetaType_comp]
      rfl
    | succ k =>
      rw [MetaCtx.lookup_cons_succ, MetaCtx.lookup_cons_succ] at h
      cases hl : MetaCtx.lookup Δ k with
      | none => simp [hl] at h
      | some U₀ =>
        simp only [hl, Option.map_some, Option.some.injEq] at h; subst h
        rw [MetaCtx.lookup_cons_succ, MetaCtx.lookup_cons_succ, hl]
        simp only [Option.map_some, shiftMetaType, renMetaType_comp]
        rfl

/-! ## Canonical η-Expansion and Identity Substitutions -/

/-- Canonical η-expansion of a neutral term `r` at simple type skeleton `α`. -/
@[expose] def etaExpand : SimpleTy → Neutral → Normal
  | .base, r => .neut r
  | .arr α₁ α₂, r => .lam (etaExpand α₂ (.app (renLFNeut Nat.succ r) (etaExpand α₁ (.var 0))))

/-- LF renaming commutes with canonical η-expansion. -/
theorem renLFNorm_etaExpand (ρ : Nat → Nat) :
    ∀ (α : SimpleTy) (r : Neutral),
      renLFNorm ρ (etaExpand α r) = etaExpand α (renLFNeut ρ r)
  | .base, _ => rfl
  | .arr α₁ α₂, r => by
      simp only [etaExpand, renLFNorm, renLFNorm_etaExpand (liftRen ρ) α₂, renLFNeut]
      rw [renLFNeut_comp, renLFNeut_comp, liftRen_succ_comp, renLFNorm_etaExpand (liftRen ρ) α₁]
      rfl

/-- Meta renaming commutes with canonical η-expansion. -/
theorem renMetaNorm_etaExpand (μ : Nat → Nat) :
    ∀ (α : SimpleTy) (r : Neutral),
      renMetaNorm μ (etaExpand α r) = etaExpand α (renMetaNeut μ r)
  | .base, _ => rfl
  | .arr α₁ α₂, r => by
      simp only [etaExpand, renMetaNorm, renMetaNorm_etaExpand μ α₂, renMetaNeut]
      rw [renLFNeut_renMetaNeut, renMetaNorm_etaExpand μ α₁]
      rfl

/-- Helper building the canonical identity substitution for skeletons `skels` starting at LF
de Bruijn offset `offset` over base `base`. -/
@[expose] def idSubstGo (base : LFBase) (offset : Nat) : List SimpleTy → LFSubst
  | [] =>
      match base with
      | .empty => .empty
      | .cvar ψ => .wk ψ
  | α :: rest => .snoc (idSubstGo base (offset + 1) rest) (etaExpand α (.var offset))

/-- Canonical η-long identity substitution `id_Ψ` for LF context `Ψ`. -/
@[expose] def idSubst (Ψ : LFCtx) : LFSubst :=
  idSubstGo Ψ.base 0 Ψ.skels

/-- Shifting `idSubstGo` by `1` increments the starting variable offset by `1`. -/
theorem renLFSubst_idSubstGo (base : LFBase) (offset : Nat) (skels : List SimpleTy) :
    renLFSubst Nat.succ (idSubstGo base offset skels) = idSubstGo base (offset + 1) skels := by
  induction skels generalizing offset with
  | nil =>
    cases base <;> rfl
  | cons α rest ih =>
    simp [idSubstGo, renLFSubst, ih, renLFNorm_etaExpand, renLFNeut]

/-- Unfolding `idSubst` on an extended LF context `Ψ.cons e`. -/
theorem idSubst_cons (e : LFEntry) (Ψ : LFCtx) :
    idSubst (Ψ.cons e) =
      .snoc (renLFSubst Nat.succ (idSubst Ψ)) (etaExpand e.ty.erase (.var 0)) := by
  simp [idSubst, LFCtx.skels, LFCtx.cons, idSubstGo, renLFSubst_idSubstGo]

/-- Meta renaming commutes with `idSubstGo`. -/
theorem renMetaSubst_idSubstGo (μ : Nat → Nat) (base : LFBase) (offset : Nat)
    (skels : List SimpleTy) :
    renMetaSubst μ (idSubstGo base offset skels) =
      idSubstGo (renMetaLFBase μ base) offset skels := by
  induction skels generalizing offset with
  | nil =>
    cases base <;> rfl
  | cons α rest ih =>
    simp [idSubstGo, renMetaSubst, ih, renMetaNorm_etaExpand, renMetaNeut]

/-- Meta renaming commutes with `idSubst`. -/
theorem renMetaSubst_idSubst (μ : Nat → Nat) (Ψ : LFCtx) :
    renMetaSubst μ (idSubst Ψ) = idSubst (renMetaLFCtx μ Ψ) := by
  simp only [idSubst, renMetaSubst_idSubstGo, renMetaLFCtx_skels]
  rfl

/-- Canonical identity meta-term representing meta-variable index `k` of meta-type `U`. -/
@[expose] def idMetaTerm (k : Nat) : MetaType → MetaTerm
  | .ctxObj Φ _ => .ctxObj Φ.eraseCtx (.mvar k (idSubst Φ))
  | .schema _ => .ctx (.ofCVar k)

/-! ## Public Semantic API Lemmas -/

/-- Size of the base simple type `.base`. -/
@[simp] theorem SimpleTy.size_base : SimpleTy.base.size = 1 := rfl

/-- Size of an arrow simple type `.arr α β`. -/
@[simp] theorem SimpleTy.size_arr (α β : SimpleTy) :
    (SimpleTy.arr α β).size = α.size + β.size + 1 := rfl

/-- Erasure of an atomic LF type is `.base`. -/
@[simp] theorem LFType.erase_atom (P : Atom) : (LFType.atom P).erase = .base := rfl

/-- Erasure of a non-dependent arrow LF type. -/
@[simp] theorem LFType.erase_imp (A B : LFType) :
    (LFType.imp A B).erase = .arr A.erase B.erase := rfl

/-- Erasure of a dependent `Π` LF type. -/
@[simp] theorem LFType.erase_pi (A B : LFType) :
    (LFType.pi A B).erase = .arr A.erase B.erase := rfl

/-- Base of the empty LF context. -/
@[simp] theorem LFCtx.base_empty : LFCtx.empty.base = .empty := rfl

/-- Entries of the empty LF context. -/
@[simp] theorem LFCtx.entries_empty : LFCtx.empty.entries = [] := rfl

/-- Skeletons of the empty LF context. -/
@[simp] theorem LFCtx.skels_empty : LFCtx.empty.skels = [] := rfl

/-- Lookup in the empty LF context always returns `none`. -/
@[simp] theorem LFCtx.lookup_empty (i : Nat) : LFCtx.empty.lookup i = none := rfl

/-- Base of `LFCtx.ofCVar ψ`. -/
@[simp] theorem LFCtx.base_ofCVar (ψ : Nat) : (LFCtx.ofCVar ψ).base = .cvar ψ := rfl

/-- Entries of `LFCtx.ofCVar ψ`. -/
@[simp] theorem LFCtx.entries_ofCVar (ψ : Nat) : (LFCtx.ofCVar ψ).entries = [] := rfl

/-- Skeletons of `LFCtx.ofCVar ψ`. -/
@[simp] theorem LFCtx.skels_ofCVar (ψ : Nat) : (LFCtx.ofCVar ψ).skels = [] := rfl

/-- Base of an extended LF context `Ψ.cons e`. -/
@[simp] theorem LFCtx.base_cons (e : LFEntry) (Ψ : LFCtx) : (Ψ.cons e).base = Ψ.base := rfl

/-- Entries of an extended LF context `Ψ.cons e`. -/
@[simp] theorem LFCtx.entries_cons (e : LFEntry) (Ψ : LFCtx) :
    (Ψ.cons e).entries = e :: Ψ.entries := rfl

/-- Skeletons of an extended LF context `Ψ.cons e`. -/
@[simp] theorem LFCtx.skels_cons (e : LFEntry) (Ψ : LFCtx) :
    (Ψ.cons e).skels = e.ty.erase :: Ψ.skels := rfl

/-- Skeletons of a literal LF context `⟨b, es⟩`. -/
theorem LFCtx.skels_mk (b : LFBase) (es : List LFEntry) :
    (LFCtx.mk b es).skels = es.map (fun e ↦ e.ty.erase) := rfl

/-- Skeletons of `Ψ` expressed as `Ψ.entries.map (·.ty.erase)`. -/
theorem LFCtx.skels_eq_map (Ψ : LFCtx) :
    Ψ.skels = Ψ.entries.map (fun e ↦ e.ty.erase) := rfl

/-- Length of `Ψ.skels` equals `Ψ.entries.length`. -/
@[simp] theorem LFCtx.length_skels (Ψ : LFCtx) : Ψ.skels.length = Ψ.entries.length :=
  List.length_map _

/-- Erased context components of `Ψ`. -/
@[simp] theorem LFCtx.base_eraseCtx (Ψ : LFCtx) : Ψ.eraseCtx.base = Ψ.base := rfl

/-- Erased context length of `Ψ`. -/
@[simp] theorem LFCtx.len_eraseCtx (Ψ : LFCtx) : Ψ.eraseCtx.len = Ψ.entries.length := rfl

/-- `LFCtx.lookup` characterization via `entries[i]?`. -/
theorem LFCtx.lookup_eq (Ψ : LFCtx) (i : Nat) :
    Ψ.lookup i = Ψ.entries[i]?.map (fun e ↦ ⟨e.kind, shiftLFType (i + 1) e.ty⟩) := rfl

/-- `CompType.isBox` on `.box`. -/
@[simp] theorem CompType.isBox_box (Ψ : LFCtx) (P : Atom) :
    (CompType.box Ψ P).isBox = true := rfl

/-- `CompType.isBox` on `.arr`. -/
@[simp] theorem CompType.isBox_arr (τ₁ τ₂ : CompType) :
    (CompType.arr τ₁ τ₂).isBox = false := rfl

/-- `CompType.isBox` on `.piBox`. -/
@[simp] theorem CompType.isBox_piBox (U : MetaType) (τ : CompType) :
    (CompType.piBox U τ).isBox = false := rfl

/-- `liftRen ρ 0 = 0`. -/
@[simp] theorem liftRen_zero (ρ : Nat → Nat) : liftRen ρ 0 = 0 := rfl

/-- `liftRen ρ (i + 1) = ρ i + 1`. -/
@[simp] theorem liftRen_succ (ρ : Nat → Nat) (i : Nat) : liftRen ρ (i + 1) = ρ i + 1 := rfl

/-- `liftRenN 0 ρ = ρ`. -/
@[simp] theorem liftRenN_zero (ρ : Nat → Nat) : liftRenN 0 ρ = ρ := rfl

/-- `liftRenN (k + 1) ρ = liftRen (liftRenN k ρ)`. -/
@[simp] theorem liftRenN_succ_eq (k : Nat) (ρ : Nat → Nat) :
    liftRenN (k + 1) ρ = liftRen (liftRenN k ρ) := rfl

/-- LF renaming on an atomic type `⟨h, args⟩`. -/
@[simp] theorem renLFAtom_mk (ρ : Nat → Nat) (h : Nat) (args : List Normal) :
    renLFAtom ρ ⟨h, args⟩ = ⟨h, args.map (renLFNorm ρ)⟩ := rfl

/-- LF renaming on `.atom`. -/
@[simp] theorem renLFType_atom (ρ : Nat → Nat) (P : Atom) :
    renLFType ρ (.atom P) = .atom (renLFAtom ρ P) := rfl

/-- LF renaming on `.imp`. -/
@[simp] theorem renLFType_imp (ρ : Nat → Nat) (A B : LFType) :
    renLFType ρ (.imp A B) = .imp (renLFType ρ A) (renLFType ρ B) := rfl

/-- LF renaming on `.pi`. -/
@[simp] theorem renLFType_pi (ρ : Nat → Nat) (A B : LFType) :
    renLFType ρ (.pi A B) = .pi (renLFType ρ A) (renLFType (liftRen ρ) B) := rfl

/-- LF renaming on an LF context entry. -/
@[simp] theorem renLFEntry_mk (ρ : Nat → Nat) (k : EntryKind) (A : LFType) :
    renLFEntry ρ ⟨k, A⟩ = ⟨k, renLFType ρ A⟩ := rfl

/-- Characterization of `shiftLFNeut`. -/
theorem shiftLFNeut_eq (k : Nat) (r : Neutral) : shiftLFNeut k r = renLFNeut (· + k) r := rfl

/-- Characterization of `shiftLFType`. -/
theorem shiftLFType_eq (k : Nat) (A : LFType) : shiftLFType k A = renLFType (· + k) A := rfl

/-- `shiftLFType` on `.atom`. -/
theorem shiftLFType_atom (k : Nat) (P : Atom) :
    shiftLFType k (.atom P) = .atom (renLFAtom (· + k) P) := rfl

/-- `shiftLFType` on `.imp`. -/
theorem shiftLFType_imp (k : Nat) (A B : LFType) :
    shiftLFType k (.imp A B) = .imp (shiftLFType k A) (shiftLFType k B) := rfl

/-- `shiftLFType` on `.pi`. -/
theorem shiftLFType_pi (k : Nat) (A B : LFType) :
    shiftLFType k (.pi A B) = .pi (shiftLFType k A) (renLFType (liftRen (· + k)) B) := rfl

/-- Meta renaming on `.empty` base. -/
@[simp] theorem renMetaLFBase_empty (μ : Nat → Nat) : renMetaLFBase μ .empty = .empty := rfl

/-- Meta renaming on `.cvar ψ` base. -/
@[simp] theorem renMetaLFBase_cvar (μ : Nat → Nat) (ψ : Nat) :
    renMetaLFBase μ (.cvar ψ) = .cvar (μ ψ) := rfl

/-- Meta renaming on an erased LF context. -/
@[simp] theorem renMetaErasedCtx_mk (μ : Nat → Nat) (b : LFBase) (n : Nat) :
    renMetaErasedCtx μ ⟨b, n⟩ = ⟨renMetaLFBase μ b, n⟩ := rfl

/-- Meta renaming on an atomic type `⟨h, args⟩`. -/
@[simp] theorem renMetaAtom_mk (μ : Nat → Nat) (h : Nat) (args : List Normal) :
    renMetaAtom μ ⟨h, args⟩ = ⟨h, args.map (renMetaNorm μ)⟩ := rfl

/-- Meta renaming on `.atom`. -/
@[simp] theorem renMetaLFType_atom (μ : Nat → Nat) (P : Atom) :
    renMetaLFType μ (.atom P) = .atom (renMetaAtom μ P) := rfl

/-- Meta renaming on `.imp`. -/
@[simp] theorem renMetaLFType_imp (μ : Nat → Nat) (A B : LFType) :
    renMetaLFType μ (.imp A B) = .imp (renMetaLFType μ A) (renMetaLFType μ B) := rfl

/-- Meta renaming on `.pi`. -/
@[simp] theorem renMetaLFType_pi (μ : Nat → Nat) (A B : LFType) :
    renMetaLFType μ (.pi A B) = .pi (renMetaLFType μ A) (renMetaLFType μ B) := rfl

/-- Meta renaming on an LF context entry. -/
@[simp] theorem renMetaLFEntry_mk (μ : Nat → Nat) (k : EntryKind) (A : LFType) :
    renMetaLFEntry μ ⟨k, A⟩ = ⟨k, renMetaLFType μ A⟩ := rfl

/-- Base of `renMetaLFCtx μ Ψ`. -/
@[simp] theorem renMetaLFCtx_base (μ : Nat → Nat) (Ψ : LFCtx) :
    (renMetaLFCtx μ Ψ).base = renMetaLFBase μ Ψ.base := rfl

/-- Entries of `renMetaLFCtx μ Ψ`. -/
@[simp] theorem renMetaLFCtx_entries (μ : Nat → Nat) (Ψ : LFCtx) :
    (renMetaLFCtx μ Ψ).entries = Ψ.entries.map (renMetaLFEntry μ) := rfl

/-- Meta renaming on the empty LF context. -/
@[simp] theorem renMetaLFCtx_empty (μ : Nat → Nat) :
    renMetaLFCtx μ LFCtx.empty = LFCtx.empty := rfl

/-- Meta renaming on `LFCtx.ofCVar ψ`. -/
@[simp] theorem renMetaLFCtx_ofCVar (μ : Nat → Nat) (ψ : Nat) :
    renMetaLFCtx μ (LFCtx.ofCVar ψ) = LFCtx.ofCVar (μ ψ) := rfl

/-- Meta renaming on an extended LF context `Ψ.cons e`. -/
@[simp] theorem renMetaLFCtx_cons (μ : Nat → Nat) (e : LFEntry) (Ψ : LFCtx) :
    renMetaLFCtx μ (Ψ.cons e) = (renMetaLFCtx μ Ψ).cons (renMetaLFEntry μ e) := rfl

/-- Meta renaming on a literal LF context `⟨b, es⟩`. -/
theorem renMetaLFCtx_mk (μ : Nat → Nat) (b : LFBase) (es : List LFEntry) :
    renMetaLFCtx μ ⟨b, es⟩ = ⟨renMetaLFBase μ b, es.map (renMetaLFEntry μ)⟩ := rfl

/-- Meta renaming on a schema element. -/
@[simp] theorem renMetaSchemaElem_mk (μ : Nat → Nat) (exts : List LFType) (body : LFType) :
    renMetaSchemaElem μ ⟨exts, body⟩ =
      ⟨exts.map (renMetaLFType μ), renMetaLFType μ body⟩ := rfl

/-- Meta renaming on the empty context schema. -/
@[simp] theorem renMetaSchema_nil (μ : Nat → Nat) : renMetaSchema μ [] = [] := rfl

/-- Meta renaming on a cons context schema. -/
@[simp] theorem renMetaSchema_cons (μ : Nat → Nat) (se : SchemaElem) (G : ContextSchema) :
    renMetaSchema μ (se :: G) = renMetaSchemaElem μ se :: renMetaSchema μ G := rfl

/-- Characterization of `renMetaSchema` as `List.map`. -/
theorem renMetaSchema_eq_map (μ : Nat → Nat) (G : ContextSchema) :
    renMetaSchema μ G = G.map (renMetaSchemaElem μ) := rfl

/-- Meta renaming on `.ctxObj`. -/
@[simp] theorem renMetaType_ctxObj (μ : Nat → Nat) (Φ : LFCtx) (P : Atom) :
    renMetaType μ (.ctxObj Φ P) = .ctxObj (renMetaLFCtx μ Φ) (renMetaAtom μ P) := rfl

/-- Meta renaming on `.schema`. -/
@[simp] theorem renMetaType_schema (μ : Nat → Nat) (G : ContextSchema) :
    renMetaType μ (.schema G) = .schema (renMetaSchema μ G) := rfl

/-- Meta renaming on `.ctxObj` meta-term. -/
@[simp] theorem renMetaTerm_ctxObj (μ : Nat → Nat) (Ψhat : ErasedCtx) (r : Neutral) :
    renMetaTerm μ (.ctxObj Ψhat r) = .ctxObj (renMetaErasedCtx μ Ψhat) (renMetaNeut μ r) := rfl

/-- Meta renaming on `.ctx` meta-term. -/
@[simp] theorem renMetaTerm_ctx (μ : Nat → Nat) (Ψ : LFCtx) :
    renMetaTerm μ (.ctx Ψ) = .ctx (renMetaLFCtx μ Ψ) := rfl

/-- Meta renaming on `.box`. -/
@[simp] theorem renMetaCompType_box (μ : Nat → Nat) (Ψ : LFCtx) (P : Atom) :
    renMetaCompType μ (.box Ψ P) = .box (renMetaLFCtx μ Ψ) (renMetaAtom μ P) := rfl

/-- Meta renaming on `.arr`. -/
@[simp] theorem renMetaCompType_arr (μ : Nat → Nat) (τ₁ τ₂ : CompType) :
    renMetaCompType μ (.arr τ₁ τ₂) = .arr (renMetaCompType μ τ₁) (renMetaCompType μ τ₂) := rfl

/-- Meta renaming on `.piBox`. -/
@[simp] theorem renMetaCompType_piBox (μ : Nat → Nat) (U : MetaType) (τ : CompType) :
    renMetaCompType μ (.piBox U τ) =
      .piBox (renMetaType μ U) (renMetaCompType (liftRen μ) τ) := rfl

/-- Meta renaming on the empty computation context. -/
@[simp] theorem renMetaCompCtx_nil (μ : Nat → Nat) : renMetaCompCtx μ [] = [] := rfl

/-- Meta renaming on a cons computation context. -/
@[simp] theorem renMetaCompCtx_cons (μ : Nat → Nat) (τ : CompType) (Γ : CompCtx) :
    renMetaCompCtx μ (τ :: Γ) = renMetaCompType μ τ :: renMetaCompCtx μ Γ := rfl

/-- Membership in `renMetaCompCtx μ Γ`. -/
theorem mem_renMetaCompCtx {μ : Nat → Nat} {Γ : CompCtx} {τ : CompType} :
    τ ∈ renMetaCompCtx μ Γ ↔ ∃ σ ∈ Γ, renMetaCompType μ σ = τ :=
  List.mem_map

/-- Characterization of `shiftMetaType`. -/
theorem shiftMetaType_eq (k : Nat) (U : MetaType) :
    shiftMetaType k U = renMetaType (· + k) U := rfl

/-- Characterization of `shiftMetaCompType`. -/
theorem shiftMetaCompType_eq (k : Nat) (τ : CompType) :
    shiftMetaCompType k τ = renMetaCompType (· + k) τ := rfl

/-- Characterization of `shiftMetaCompCtx`. -/
theorem shiftMetaCompCtx_eq (k : Nat) (Γ : CompCtx) :
    shiftMetaCompCtx k Γ = renMetaCompCtx (· + k) Γ := rfl

/-- `shiftMetaCompCtx` on `[]`. -/
@[simp] theorem shiftMetaCompCtx_nil (k : Nat) : shiftMetaCompCtx k [] = [] := rfl

/-- `shiftMetaCompCtx` on `τ :: Γ`. -/
@[simp] theorem shiftMetaCompCtx_cons (k : Nat) (τ : CompType) (Γ : CompCtx) :
    shiftMetaCompCtx k (τ :: Γ) = shiftMetaCompType k τ :: shiftMetaCompCtx k Γ := rfl

/-- Lookup in the empty meta-context always returns `none`. -/
@[simp] theorem MetaCtx.lookup_nil (k : Nat) : MetaCtx.lookup [] k = none := rfl

/-- Characterization of `idSubst` via `idSubstGo`. -/
theorem idSubst_eq_go (Ψ : LFCtx) : idSubst Ψ = idSubstGo Ψ.base 0 Ψ.skels := rfl

/-- `idMetaTerm` on `.ctxObj`. -/
@[simp] theorem idMetaTerm_ctxObj (k : Nat) (Φ : LFCtx) (P : Atom) :
    idMetaTerm k (.ctxObj Φ P) = .ctxObj Φ.eraseCtx (.mvar k (idSubst Φ)) := rfl

/-- `idMetaTerm` on `.schema`. -/
@[simp] theorem idMetaTerm_schema (k : Nat) (G : ContextSchema) :
    idMetaTerm k (.schema G) = .ctx (.ofCVar k) := rfl

end Papers.arxiv_2311_10439
