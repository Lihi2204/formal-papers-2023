module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00060.ProofSystem

/-!
# Hereditary Harrop Logic Programs, Uniform Proofs, and Distributed Proof Search

This module formalizes Section 4.5 and the general proof-search framework of Chapter 3 of Harald
Ruess and Natarajan Shankar, *Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`,
`main.tex:565-579, 832-887`): Horn clauses, first-order hereditary Harrop `D`- and `G`-formulas,
uniform proofs with backchaining (Miller et al. 1991), soundness into Cyberlogic, completeness of
uniform proofs for the intuitionistic hereditary Harrop fragment, and the three-step distributed
proof-search operational semantics.

## Main definitions

- `HAtom`: Cyberlogic atoms and atomic attestations `k ▷ r(t₁, …, tₙ)` (`main.tex:836, 864`).
- `HornClause`: Horn clauses `φ₁ ∧ … ∧ φₙ ⇒ φ` (`main.tex:835-836`).
- `DFormula`, `GFormula`: hereditary Harrop program (`D`) and goal (`G`) formulas
  (`main.tex:855-863`).
- `UniformProof`, `Backchain`: goal-directed uniform proof system (`main.tex:865-875`).
- `HHIntuitionisticDeriv`: intuitionistic sequent calculus over hereditary Harrop formulas.
- `DistributedGoal`, `DistributedStep`, `DistributedTrace`: three-step distributed proof search
  (decompose, delegate query, reply with partial proof; `main.tex:841-850`).

## Main results

- `UniformProof.toDeriv`, `Backchain.toDeriv`: soundness of uniform proofs into Cyberlogic `Deriv`.
- `hhIntuitionistic_iff_uniformProof`: Miller–Nadathur–Pfenning–Scedrov completeness — hereditary
  Harrop formulas form an abstract logic programming language (`main.tex:868`).
- `distributedTrace_sound`: soundness of distributed proof search into `UniformProof` and `Deriv`.
-/

public section

namespace Papers.arxiv_2304_00060

universe u

/-! ### Atomic Formulas, Atomic Attestations, and Horn Clauses (`main.tex:835-839, 864`) -/

/-- A Cyberlogic logic-programming atom (`main.tex:836, 864`): either a bare predicate atom
`r(t₁, …, tₙ)` or an atomic attestation `k ▷ r(t₁, …, tₙ)`. -/
inductive HAtom (sig : Signature.{u}) (ctx : List sig.SortId) : Type u where
  /-- Bare relational atom `r(t₁, …, tₙ)`. -/
  | rel {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
      (ts : (i : Fin n) → Term sig ctx (args i)) : HAtom sig ctx
  /-- Atomic attestation `k ▷ r(t₁, …, tₙ)`. -/
  | attest (k : PrincipalTerm sig ctx) {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
      (ts : (i : Fin n) → Term sig ctx (args i)) : HAtom sig ctx

namespace HAtom

/-- Embed an `HAtom` into a Cyberlogic `Formula`. -/
@[expose]
def toFormula {sig : Signature.{u}} {ctx : List sig.SortId} :
    HAtom sig ctx → Formula sig ctx
  | .rel r ts => .rel r ts
  | .attest k r ts => .attest k (.rel r ts)

/-- Rename free variables in an `HAtom`. -/
@[expose]
def rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId} (ρ : Renaming ctx ctx') :
    HAtom sig ctx → HAtom sig ctx'
  | .rel r ts => .rel r (fun i ↦ Term.rename ρ (ts i))
  | .attest k r ts => .attest (Term.rename ρ k) r (fun i ↦ Term.rename ρ (ts i))

/-- Shift an `HAtom` under a newly bound variable of sort `s`. -/
@[expose]
def shift {sig : Signature.{u}} {ctx : List sig.SortId} (s : sig.SortId) (a : HAtom sig ctx) :
    HAtom sig (s :: ctx) :=
  a.rename (Renaming.shift s)

/-- Substitute terms into an `HAtom`. -/
@[expose]
def subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') :
    HAtom sig ctx → HAtom sig ctx'
  | .rel r ts => .rel r (fun i ↦ Term.subst σ (ts i))
  | .attest k r ts => .attest (Term.subst σ k) r (fun i ↦ Term.subst σ (ts i))

/-- Substitute a single term `t` for de Bruijn index `0` in an `HAtom`. -/
@[expose]
def subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (a : HAtom sig (s :: ctx)) (t : Term sig ctx s) : HAtom sig ctx :=
  a.subst (Subst.single t)

/-- `toFormula` commutes with `rename`. -/
theorem toFormula_rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (ρ : Renaming ctx ctx') (a : HAtom sig ctx) :
    (a.rename ρ).toFormula = Formula.rename ρ a.toFormula := by
  cases a <;> rfl

/-- `toFormula` commutes with `shift`. -/
theorem toFormula_shift {sig : Signature.{u}} {ctx : List sig.SortId}
    (s : sig.SortId) (a : HAtom sig ctx) :
    (a.shift s).toFormula = Formula.shift s a.toFormula :=
  toFormula_rename (Renaming.shift s) a

/-- `toFormula` commutes with `subst`. -/
theorem toFormula_subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (a : HAtom sig ctx) :
    (a.subst σ).toFormula = Formula.subst σ a.toFormula := by
  cases a <;> rfl

/-- `toFormula` commutes with `subst0`. -/
theorem toFormula_subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (a : HAtom sig (s :: ctx)) (t : Term sig ctx s) :
    (a.subst0 t).toFormula = Formula.subst0 a.toFormula t :=
  toFormula_subst (Subst.single t) a

end HAtom

/-! ### Hereditary Harrop `D`-Formulas and `G`-Formulas (`main.tex:852-864`) -/

mutual
  /-- Hereditary Harrop program formulas (`D`-formulas, `main.tex:856`):
  `D ::= A | G ⇒ A | (∀ x) D | D ∧ D`. -/
  inductive DFormula (sig : Signature.{u}) : List sig.SortId → Type u where
    /-- Atomic program fact `A`. -/
    | atom {ctx : List sig.SortId} (a : HAtom sig ctx) : DFormula sig ctx
    /-- Definite clause `G ⇒ A`. -/
    | imp {ctx : List sig.SortId} (g : GFormula sig ctx) (a : HAtom sig ctx) : DFormula sig ctx
    /-- Universally quantified program `(∀ x : s) D`. -/
    | all {ctx : List sig.SortId} (s : sig.SortId) (d : DFormula sig (s :: ctx)) : DFormula sig ctx
    /-- Conjunction of program clauses `D₁ ∧ D₂`. -/
    | and {ctx : List sig.SortId} (d₁ d₂ : DFormula sig ctx) : DFormula sig ctx

  /-- Hereditary Harrop goal/query formulas (`G`-formulas, `main.tex:857-862`):
  `G ::= A | G ∧ G | G ∨ G | (∃ x) G | D ⇒ G | (∀ x) G`. -/
  inductive GFormula (sig : Signature.{u}) : List sig.SortId → Type u where
    /-- Atomic query `A`. -/
    | atom {ctx : List sig.SortId} (a : HAtom sig ctx) : GFormula sig ctx
    /-- Conjunctive query `G₁ ∧ G₂`. -/
    | and {ctx : List sig.SortId} (g₁ g₂ : GFormula sig ctx) : GFormula sig ctx
    /-- Disjunctive query `G₁ ∨ G₂`. -/
    | or {ctx : List sig.SortId} (g₁ g₂ : GFormula sig ctx) : GFormula sig ctx
    /-- Existential query `(∃ x : s) G`. -/
    | ex {ctx : List sig.SortId} (s : sig.SortId) (g : GFormula sig (s :: ctx)) : GFormula sig ctx
    /-- Hypothetical query `D ⇒ G` (augment program with `D` while solving `G`). -/
    | imp {ctx : List sig.SortId} (d : DFormula sig ctx) (g : GFormula sig ctx) : GFormula sig ctx
    /-- Generic/universal query `(∀ x : s) G` (generate a fresh name for `x`). -/
    | all {ctx : List sig.SortId} (s : sig.SortId) (g : GFormula sig (s :: ctx)) : GFormula sig ctx
end

mutual
  /-- Embed a `DFormula` into a Cyberlogic `Formula`. -/
  @[expose]
  def DFormula.toFormula {sig : Signature.{u}} {ctx : List sig.SortId} :
      DFormula sig ctx → Formula sig ctx
    | .atom a => a.toFormula
    | .imp g a => .imp g.toFormula a.toFormula
    | .all s d => .all s d.toFormula
    | .and d₁ d₂ => .and d₁.toFormula d₂.toFormula

  /-- Embed a `GFormula` into a Cyberlogic `Formula`. -/
  @[expose]
  def GFormula.toFormula {sig : Signature.{u}} {ctx : List sig.SortId} :
      GFormula sig ctx → Formula sig ctx
    | .atom a => a.toFormula
    | .and g₁ g₂ => .and g₁.toFormula g₂.toFormula
    | .or g₁ g₂ => .or g₁.toFormula g₂.toFormula
    | .ex s g => .ex s g.toFormula
    | .imp d g => .imp d.toFormula g.toFormula
    | .all s g => .all s g.toFormula
end

mutual
  /-- Rename free variables in a `DFormula`. -/
  @[expose]
  def DFormula.rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') : DFormula sig ctx → DFormula sig ctx'
    | .atom a => .atom (a.rename ρ)
    | .imp g a => .imp (g.rename ρ) (a.rename ρ)
    | .all s d => .all s (d.rename (Renaming.lift s ρ))
    | .and d₁ d₂ => .and (d₁.rename ρ) (d₂.rename ρ)

  /-- Rename free variables in a `GFormula`. -/
  @[expose]
  def GFormula.rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') : GFormula sig ctx → GFormula sig ctx'
    | .atom a => .atom (a.rename ρ)
    | .and g₁ g₂ => .and (g₁.rename ρ) (g₂.rename ρ)
    | .or g₁ g₂ => .or (g₁.rename ρ) (g₂.rename ρ)
    | .ex s g => .ex s (g.rename (Renaming.lift s ρ))
    | .imp d g => .imp (d.rename ρ) (g.rename ρ)
    | .all s g => .all s (g.rename (Renaming.lift s ρ))
end

/-- Shift a `DFormula` under a newly bound variable of sort `s`. -/
@[expose]
def DFormula.shift {sig : Signature.{u}} {ctx : List sig.SortId} (s : sig.SortId)
    (d : DFormula sig ctx) : DFormula sig (s :: ctx) :=
  d.rename (Renaming.shift s)

/-- Shift a `GFormula` under a newly bound variable of sort `s`. -/
@[expose]
def GFormula.shift {sig : Signature.{u}} {ctx : List sig.SortId} (s : sig.SortId)
    (g : GFormula sig ctx) : GFormula sig (s :: ctx) :=
  g.rename (Renaming.shift s)

mutual
  /-- Substitute terms into a `DFormula`. -/
  @[expose]
  def DFormula.subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (σ : Subst sig ctx ctx') : DFormula sig ctx → DFormula sig ctx'
    | .atom a => .atom (a.subst σ)
    | .imp g a => .imp (g.subst σ) (a.subst σ)
    | .all s d => .all s (d.subst (Subst.lift s σ))
    | .and d₁ d₂ => .and (d₁.subst σ) (d₂.subst σ)

  /-- Substitute terms into a `GFormula`. -/
  @[expose]
  def GFormula.subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (σ : Subst sig ctx ctx') : GFormula sig ctx → GFormula sig ctx'
    | .atom a => .atom (a.subst σ)
    | .and g₁ g₂ => .and (g₁.subst σ) (g₂.subst σ)
    | .or g₁ g₂ => .or (g₁.subst σ) (g₂.subst σ)
    | .ex s g => .ex s (g.subst (Subst.lift s σ))
    | .imp d g => .imp (d.subst σ) (g.subst σ)
    | .all s g => .all s (g.subst (Subst.lift s σ))
end

/-- Substitute a single term `t` for de Bruijn index `0` in a `DFormula`. -/
@[expose]
def DFormula.subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (d : DFormula sig (s :: ctx)) (t : Term sig ctx s) : DFormula sig ctx :=
  d.subst (Subst.single t)

/-- Substitute a single term `t` for de Bruijn index `0` in a `GFormula`. -/
@[expose]
def GFormula.subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (g : GFormula sig (s :: ctx)) (t : Term sig ctx s) : GFormula sig ctx :=
  g.subst (Subst.single t)

@[simp] theorem HAtom.rename_attest {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (ρ : Renaming ctx ctx') (k : PrincipalTerm sig ctx)
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    (HAtom.attest k r ts).rename ρ =
      .attest (Term.rename ρ k) r (fun i ↦ Term.rename ρ (ts i)) := rfl

@[simp] theorem HAtom.subst_attest {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (k : PrincipalTerm sig ctx)
    {n : ℕ} {args : Fin n → sig.SortId} (r : sig.Rel n args)
    (ts : ∀ i : Fin n, Term sig ctx (args i)) :
    (HAtom.attest k r ts).subst σ =
      .attest (Term.subst σ k) r (fun i ↦ Term.subst σ (ts i)) := rfl

@[simp] theorem DFormula.rename_imp {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (ρ : Renaming ctx ctx') (g : GFormula sig ctx) (a : HAtom sig ctx) :
    (DFormula.imp g a).rename ρ = .imp (g.rename ρ) (a.rename ρ) := rfl

@[simp] theorem DFormula.subst_imp {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (g : GFormula sig ctx) (a : HAtom sig ctx) :
    (DFormula.imp g a).subst σ = .imp (g.subst σ) (a.subst σ) := rfl

@[simp] theorem DFormula.subst0_imp {sig : Signature.{u}} {ctx : List sig.SortId}
    {s : sig.SortId} (g : GFormula sig (s :: ctx)) (a : HAtom sig (s :: ctx))
    (t : Term sig ctx s) :
    (DFormula.imp g a).subst0 t = .imp (g.subst (Subst.single t)) (a.subst (Subst.single t)) := rfl

@[simp] theorem GFormula.rename_atom {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (ρ : Renaming ctx ctx') (a : HAtom sig ctx) :
    (GFormula.atom a).rename ρ = .atom (a.rename ρ) := rfl

@[simp] theorem GFormula.subst_atom {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (a : HAtom sig ctx) :
    (GFormula.atom a).subst σ = .atom (a.subst σ) := rfl

@[simp] theorem GFormula.subst_imp {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (d : DFormula sig ctx) (g : GFormula sig ctx) :
    (GFormula.imp d g).subst σ = .imp (d.subst σ) (g.subst σ) := rfl

@[simp] theorem GFormula.subst_all {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (s : sig.SortId) (g : GFormula sig (s :: ctx)) :
    (GFormula.all s g).subst σ = .all s (g.subst (Subst.lift s σ)) := rfl

@[simp] theorem DFormula.subst_atom {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (a : HAtom sig ctx) :
    (DFormula.atom a).subst σ = .atom (a.subst σ) := rfl

mutual
  /-- `DFormula.toFormula` commutes with `rename`. -/
  theorem DFormula.toFormula_rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') : ∀ (d : DFormula sig ctx),
      (d.rename ρ).toFormula = Formula.rename ρ d.toFormula
    | .atom a => a.toFormula_rename ρ
    | .imp g a => by
      simp only [DFormula.rename, DFormula.toFormula, Formula.rename,
        GFormula.toFormula_rename ρ g, HAtom.toFormula_rename ρ a]
    | .all s d => by
      simp only [DFormula.rename, DFormula.toFormula, Formula.rename,
        DFormula.toFormula_rename (Renaming.lift s ρ) d]
    | .and d₁ d₂ => by
      simp only [DFormula.rename, DFormula.toFormula, Formula.rename,
        DFormula.toFormula_rename ρ d₁, DFormula.toFormula_rename ρ d₂]

  /-- `GFormula.toFormula` commutes with `rename`. -/
  theorem GFormula.toFormula_rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') : ∀ (g : GFormula sig ctx),
      (g.rename ρ).toFormula = Formula.rename ρ g.toFormula
    | .atom a => a.toFormula_rename ρ
    | .and g₁ g₂ => by
      simp only [GFormula.rename, GFormula.toFormula, Formula.rename,
        GFormula.toFormula_rename ρ g₁, GFormula.toFormula_rename ρ g₂]
    | .or g₁ g₂ => by
      simp only [GFormula.rename, GFormula.toFormula, Formula.rename,
        GFormula.toFormula_rename ρ g₁, GFormula.toFormula_rename ρ g₂]
    | .ex s g => by
      simp only [GFormula.rename, GFormula.toFormula, Formula.rename,
        GFormula.toFormula_rename (Renaming.lift s ρ) g]
    | .imp d g => by
      simp only [GFormula.rename, GFormula.toFormula, Formula.rename,
        DFormula.toFormula_rename ρ d, GFormula.toFormula_rename ρ g]
    | .all s g => by
      simp only [GFormula.rename, GFormula.toFormula, Formula.rename,
        GFormula.toFormula_rename (Renaming.lift s ρ) g]
end

/-- `DFormula.toFormula` commutes with `shift`. -/
theorem DFormula.toFormula_shift {sig : Signature.{u}} {ctx : List sig.SortId}
    (s : sig.SortId) (d : DFormula sig ctx) :
    (d.shift s).toFormula = Formula.shift s d.toFormula :=
  d.toFormula_rename (Renaming.shift s)

/-- `GFormula.toFormula` commutes with `shift`. -/
theorem GFormula.toFormula_shift {sig : Signature.{u}} {ctx : List sig.SortId}
    (s : sig.SortId) (g : GFormula sig ctx) :
    (g.shift s).toFormula = Formula.shift s g.toFormula :=
  g.toFormula_rename (Renaming.shift s)

mutual
  /-- `DFormula.toFormula` commutes with `subst`. -/
  theorem DFormula.toFormula_subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (σ : Subst sig ctx ctx') : ∀ (d : DFormula sig ctx),
      (d.subst σ).toFormula = Formula.subst σ d.toFormula
    | .atom a => a.toFormula_subst σ
    | .imp g a => by
      simp only [DFormula.subst, DFormula.toFormula, Formula.subst,
        GFormula.toFormula_subst σ g, HAtom.toFormula_subst σ a]
    | .all s d => by
      simp only [DFormula.subst, DFormula.toFormula, Formula.subst,
        DFormula.toFormula_subst (Subst.lift s σ) d]
    | .and d₁ d₂ => by
      simp only [DFormula.subst, DFormula.toFormula, Formula.subst,
        DFormula.toFormula_subst σ d₁, DFormula.toFormula_subst σ d₂]

  /-- `GFormula.toFormula` commutes with `subst`. -/
  theorem GFormula.toFormula_subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (σ : Subst sig ctx ctx') : ∀ (g : GFormula sig ctx),
      (g.subst σ).toFormula = Formula.subst σ g.toFormula
    | .atom a => a.toFormula_subst σ
    | .and g₁ g₂ => by
      simp only [GFormula.subst, GFormula.toFormula, Formula.subst,
        GFormula.toFormula_subst σ g₁, GFormula.toFormula_subst σ g₂]
    | .or g₁ g₂ => by
      simp only [GFormula.subst, GFormula.toFormula, Formula.subst,
        GFormula.toFormula_subst σ g₁, GFormula.toFormula_subst σ g₂]
    | .ex s g => by
      simp only [GFormula.subst, GFormula.toFormula, Formula.subst,
        GFormula.toFormula_subst (Subst.lift s σ) g]
    | .imp d g => by
      simp only [GFormula.subst, GFormula.toFormula, Formula.subst,
        DFormula.toFormula_subst σ d, GFormula.toFormula_subst σ g]
    | .all s g => by
      simp only [GFormula.subst, GFormula.toFormula, Formula.subst,
        GFormula.toFormula_subst (Subst.lift s σ) g]
end

/-- `DFormula.toFormula` commutes with `subst0`. -/
theorem DFormula.toFormula_subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (d : DFormula sig (s :: ctx)) (t : Term sig ctx s) :
    (d.subst0 t).toFormula = Formula.subst0 d.toFormula t :=
  d.toFormula_subst (Subst.single t)

/-- `GFormula.toFormula` commutes with `subst0`. -/
theorem GFormula.toFormula_subst0 {sig : Signature.{u}} {ctx : List sig.SortId} {s : sig.SortId}
    (g : GFormula sig (s :: ctx)) (t : Term sig ctx s) :
    (g.subst0 t).toFormula = Formula.subst0 g.toFormula t :=
  g.toFormula_subst (Subst.single t)

/-- A Horn clause `φ₁ ∧ … ∧ φₙ ⇒ φ` over Cyberlogic atoms/atomic attestations
(`main.tex:835-836`). -/
@[ext]
structure HornClause (sig : Signature.{u}) (ctx : List sig.SortId) : Type u where
  /-- Premise atoms `φ₁, …, φₙ`. -/
  premises : List (HAtom sig ctx)
  /-- Conclusion atom `φ`. -/
  head : HAtom sig ctx

namespace HornClause

/-- Conjoin a non-empty list of atoms into a `GFormula`. -/
@[expose]
def conjAtoms {sig : Signature.{u}} {ctx : List sig.SortId} :
    (a : HAtom sig ctx) → List (HAtom sig ctx) → GFormula sig ctx
  | a, [] => .atom a
  | a, b :: rest => .and (.atom a) (conjAtoms b rest)

/-- Embed a `HornClause` as a hereditary Harrop `DFormula` (`main.tex:835-836, 856`). -/
@[expose]
def toDFormula {sig : Signature.{u}} {ctx : List sig.SortId} (hc : HornClause sig ctx) :
    DFormula sig ctx :=
  match hc.premises with
  | [] => .atom hc.head
  | a :: rest => .imp (conjAtoms a rest) hc.head

/-- Embed a `HornClause` directly as a Cyberlogic `Formula`. -/
@[expose]
def toFormula {sig : Signature.{u}} {ctx : List sig.SortId} (hc : HornClause sig ctx) :
    Formula sig ctx :=
  hc.toDFormula.toFormula

end HornClause

/-! ### Uniform Proofs and Backchaining (Miller et al. 1991, `main.tex:865-875`) -/

mutual
  /-- Uniform proofs `P ⊢_U G` for hereditary Harrop formulas (`main.tex:865-875`, Miller et al.
  1991): every non-atomic goal is decomposed by its right rule, and atomic goals are solved by
  backchaining on a clause in `P`. -/
  inductive UniformProof (sig : Signature.{u}) :
      {ctx : List sig.SortId} → List (DFormula sig ctx) → GFormula sig ctx → Prop where
    /-- Backchain on a program clause `d ∈ P` to prove an atomic goal `a`. -/
    | backchain {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
        {d : DFormula sig ctx} {a : HAtom sig ctx} :
        d ∈ P → Backchain sig P d a → UniformProof sig P (.atom a)
    /-- Right conjunction rule for goal `g₁ ∧ g₂`. -/
    | andR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
        UniformProof sig P g₁ → UniformProof sig P g₂ → UniformProof sig P (.and g₁ g₂)
    /-- Left injection for disjunctive goal `g₁ ∨ g₂`. -/
    | orR1 {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
        UniformProof sig P g₁ → UniformProof sig P (.or g₁ g₂)
    /-- Right injection for disjunctive goal `g₁ ∨ g₂`. -/
    | orR2 {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
        UniformProof sig P g₂ → UniformProof sig P (.or g₁ g₂)
    /-- Existential goal instantiation `∃ x : s, g` with witness term `t`. -/
    | exR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
        {g : GFormula sig (s :: ctx)} (t : Term sig ctx s) :
        UniformProof sig P (g.subst0 t) → UniformProof sig P (.ex s g)
    /-- Hypothetical goal `d ⇒ g`: augment the program with `d` while solving `g`. -/
    | impR {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
        {d : DFormula sig ctx} {g : GFormula sig ctx} :
        UniformProof sig (d :: P) g → UniformProof sig P (.imp d g)
    /-- Generic goal `∀ x : s, g`: introduce a fresh eigenvariable of sort `s`. -/
    | allR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
        {g : GFormula sig (s :: ctx)} :
        UniformProof sig (P.map (DFormula.shift s)) g → UniformProof sig P (.all s g)

  /-- Focused backchaining judgment `P; d ≫ a`: clause `d` derives atomic goal `a` under program
  `P` (`main.tex:838-839, 865-875`). -/
  inductive Backchain (sig : Signature.{u}) :
      {ctx : List sig.SortId} → List (DFormula sig ctx) → DFormula sig ctx →
      HAtom sig ctx → Prop where
    /-- Immediate match of an atomic fact `a`. -/
    | init {ctx : List sig.SortId} {P : List (DFormula sig ctx)} (a : HAtom sig ctx) :
        Backchain sig P (.atom a) a
    /-- Backchain on `g ⇒ a` by uniformly proving the premise goal `g`. -/
    | impL {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
        {g : GFormula sig ctx} {a : HAtom sig ctx} :
        UniformProof sig P g → Backchain sig P (.imp g a) a
    /-- Project left conjunct of `d₁ ∧ d₂`. -/
    | andL1 {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
        {d₁ d₂ : DFormula sig ctx} {a : HAtom sig ctx} :
        Backchain sig P d₁ a → Backchain sig P (.and d₁ d₂) a
    /-- Project right conjunct of `d₁ ∧ d₂`. -/
    | andL2 {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
        {d₁ d₂ : DFormula sig ctx} {a : HAtom sig ctx} :
        Backchain sig P d₂ a → Backchain sig P (.and d₁ d₂) a
    /-- Instantiate universally quantified clause `∀ x : s, d` with term `t`. -/
    | allL {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
        {d : DFormula sig (s :: ctx)} {a : HAtom sig ctx} (t : Term sig ctx s) :
        Backchain sig P (d.subst0 t) a → Backchain sig P (.all s d) a
end

mutual
  /-- Soundness of uniform proofs into Cyberlogic `Deriv` (`main.tex:865-875`). -/
  theorem UniformProof.toDeriv {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {g : GFormula sig ctx} :
      UniformProof sig P g → Deriv sig (P.map DFormula.toFormula) g.toFormula
    | .backchain hmem hb =>
      Deriv.cut_same (Deriv.id _ (List.mem_map_of_mem hmem)) hb.toDeriv
    | .andR h₁ h₂ => Deriv.andR h₁.toDeriv h₂.toDeriv
    | .orR1 h => Deriv.orR1 h.toDeriv
    | .orR2 h => Deriv.orR2 h.toDeriv
    | .exR t h =>
      Deriv.exR t (by simpa only [GFormula.toFormula_subst0] using h.toDeriv)
    | .impR h => Deriv.impR h.toDeriv
    | .allR (s := s) h => by
      refine Deriv.allR ?_
      have hmap : List.map (Formula.shift s) (List.map DFormula.toFormula P) =
          List.map DFormula.toFormula (List.map (DFormula.shift s) P) := by
        simp only [List.map_map]
        congr 1; funext d; exact (d.toFormula_shift s).symm
      rw [hmap]
      exact h.toDeriv

  /-- Soundness of backchaining into Cyberlogic `Deriv`. -/
  theorem Backchain.toDeriv {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {d : DFormula sig ctx} {a : HAtom sig ctx} :
      Backchain sig P d a →
        Deriv sig (d.toFormula :: P.map DFormula.toFormula) a.toFormula
    | .init a => Deriv.id a.toFormula List.mem_cons_self
    | .impL hg =>
      Deriv.impL List.mem_cons_self
        (hg.toDeriv.weaken (fun _ h ↦ List.mem_cons_of_mem _ h))
        (Deriv.id _ List.mem_cons_self)
    | .andL1 hb =>
      Deriv.andL List.mem_cons_self
        (hb.toDeriv.weaken (fun _ h ↦ by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))))
    | .andL2 hb =>
      Deriv.andL List.mem_cons_self
        (hb.toDeriv.weaken (fun _ h ↦ by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))))
    | .allL (d := d) t hb => by
      refine Deriv.allL t List.mem_cons_self ?_
      have hsub : Formula.subst0 d.toFormula t = (d.subst0 t).toFormula :=
        (d.toFormula_subst0 t).symm
      rw [hsub]
      exact hb.toDeriv.weaken (fun _ h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
end

mutual
  /-- Context weakening for uniform proofs. -/
  theorem UniformProof.weaken {sig : Signature.{u}} {ctx : List sig.SortId}
      {P Q : List (DFormula sig ctx)} {g : GFormula sig ctx}
      (h : UniformProof sig P g) (hsub : ∀ d ∈ P, d ∈ Q) : UniformProof sig Q g :=
    match h with
    | .backchain hmem hb => .backchain (hsub _ hmem) (hb.weaken hsub)
    | .andR h₁ h₂ => .andR (h₁.weaken hsub) (h₂.weaken hsub)
    | .orR1 h₁ => .orR1 (h₁.weaken hsub)
    | .orR2 h₂ => .orR2 (h₂.weaken hsub)
    | .exR t h₁ => .exR t (h₁.weaken hsub)
    | .impR h₁ => .impR (h₁.weaken (fun _ hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub _ hx')))
    | .allR h₁ => .allR (h₁.weaken (fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
        exact List.mem_map_of_mem (hsub d hd)))

  /-- Context weakening for backchaining. -/
  theorem Backchain.weaken {sig : Signature.{u}} {ctx : List sig.SortId}
      {P Q : List (DFormula sig ctx)} {d : DFormula sig ctx} {a : HAtom sig ctx}
      (h : Backchain sig P d a) (hsub : ∀ x ∈ P, x ∈ Q) : Backchain sig Q d a :=
    match h with
    | .init a => .init a
    | .impL hg => .impL (hg.weaken hsub)
    | .andL1 hb => .andL1 (hb.weaken hsub)
    | .andL2 hb => .andL2 (hb.weaken hsub)
    | .allL t hb => .allL t (hb.weaken hsub)
end

/-- Renaming composition on `HAtom`. -/
private lemma HAtom.rename_comp {sig : Signature.{u}} {c₁ c₂ c₃ : List sig.SortId}
    (r₂ : Renaming c₂ c₃) (r₁ : Renaming c₁ c₂) (a : HAtom sig c₁) :
    a.rename (r₂.comp r₁) = (a.rename r₁).rename r₂ := by
  cases a with
  | rel r ts =>
    simp only [HAtom.rename]; congr 1; funext i; exact (Term.rename_comp r₂ r₁ (ts i)).symm
  | attest k r ts =>
    simp only [HAtom.rename, (Term.rename_comp r₂ r₁ k).symm]
    congr 1; funext i; exact (Term.rename_comp r₂ r₁ (ts i)).symm

/-- Lifting commutes with renaming composition. -/
private lemma renaming_lift_comp {S : Type u} {c₁ c₂ c₃ : List S} (s : S)
    (r₂ : Renaming c₂ c₃) (r₁ : Renaming c₁ c₂) :
    Renaming.lift s (r₂.comp r₁) = (Renaming.lift s r₂).comp (Renaming.lift s r₁) := by
  ext _ v; cases v <;> rfl

mutual
  /-- Renaming composition on `DFormula`. -/
  private lemma DFormula.rename_comp {sig : Signature.{u}} {c₁ c₂ c₃ : List sig.SortId}
      (r₂ : Renaming c₂ c₃) (r₁ : Renaming c₁ c₂) :
      ∀ (d : DFormula sig c₁), d.rename (r₂.comp r₁) = (d.rename r₁).rename r₂
    | .atom a => by simp only [DFormula.rename, HAtom.rename_comp]
    | .imp g a => by simp only [DFormula.rename, GFormula.rename_comp r₂ r₁ g, HAtom.rename_comp]
    | .all s d => by
      simp only [DFormula.rename, renaming_lift_comp, DFormula.rename_comp]
    | .and d₁ d₂ => by
      simp only [DFormula.rename, DFormula.rename_comp r₂ r₁ d₁, DFormula.rename_comp r₂ r₁ d₂]

  /-- Renaming composition on `GFormula`. -/
  private lemma GFormula.rename_comp {sig : Signature.{u}} {c₁ c₂ c₃ : List sig.SortId}
      (r₂ : Renaming c₂ c₃) (r₁ : Renaming c₁ c₂) :
      ∀ (g : GFormula sig c₁), g.rename (r₂.comp r₁) = (g.rename r₁).rename r₂
    | .atom a => by simp only [GFormula.rename, HAtom.rename_comp]
    | .and g₁ g₂ => by
      simp only [GFormula.rename, GFormula.rename_comp r₂ r₁ g₁, GFormula.rename_comp r₂ r₁ g₂]
    | .or g₁ g₂ => by
      simp only [GFormula.rename, GFormula.rename_comp r₂ r₁ g₁, GFormula.rename_comp r₂ r₁ g₂]
    | .ex s g => by
      simp only [GFormula.rename, renaming_lift_comp, GFormula.rename_comp]
    | .imp d g => by
      simp only [GFormula.rename, DFormula.rename_comp r₂ r₁ d, GFormula.rename_comp r₂ r₁ g]
    | .all s g => by
      simp only [GFormula.rename, renaming_lift_comp, GFormula.rename_comp]
end

/-- Helper: lifting preserves the renaming-substitution commutation square. -/
private lemma lift_rename_subst_sq {sig : Signature.{u}} {a₁ a₂ a₃ a₄ : List sig.SortId}
    (q : sig.SortId) (ra : Renaming a₂ a₄) (σa : Subst sig a₁ a₂)
    (ra' : Renaming a₁ a₃) (σa' : Subst sig a₃ a₄)
    (ha : (Subst.ofRenaming ra).comp σa = σa'.comp (Subst.ofRenaming ra')) :
    (Subst.ofRenaming (Renaming.lift q ra)).comp (Subst.lift q σa) =
      (Subst.lift q σa').comp (Subst.ofRenaming (Renaming.lift q ra')) := by
  ext _ v
  cases v with
  | zero => rfl
  | succ v =>
    have hv := congrArg (fun τ ↦ τ.toFun v) ha
    simp only [Subst.comp_toFun, Subst.ofRenaming_toFun, Term.subst_var,
      Term.subst_ofRenaming] at hv
    change Term.subst (Subst.ofRenaming (Renaming.lift q ra)) (Term.shift q (σa.toFun v)) =
      Term.subst (Subst.lift q σa') (Term.var (Var.succ (ra'.toFun v)))
    rw [Term.subst_ofRenaming]
    change Term.rename (Renaming.lift q ra) (Term.rename (Renaming.shift q) (σa.toFun v)) =
      Term.shift q (σa'.toFun (ra'.toFun v))
    rw [Term.rename_comp, show (Renaming.lift q ra).comp (Renaming.shift q) =
      (Renaming.shift q).comp ra from by ext _ u; rfl, ← Term.rename_comp]
    exact congrArg (Term.rename (Renaming.shift q)) hv

/-- Renaming-substitution commutation on `HAtom`. -/
private lemma HAtom.rename_subst_comm {sig : Signature.{u}} {a₁ a₂ a₃ a₄ : List sig.SortId}
    (ra : Renaming a₂ a₄) (σa : Subst sig a₁ a₂)
    (ra' : Renaming a₁ a₃) (σa' : Subst sig a₃ a₄)
    (ha : (Subst.ofRenaming ra).comp σa = σa'.comp (Subst.ofRenaming ra'))
    (a : HAtom sig a₁) : (a.subst σa).rename ra = (a.rename ra').subst σa' := by
  have hT : ∀ {x} (e : Term sig a₁ x),
      Term.rename ra (Term.subst σa e) = Term.subst σa' (Term.rename ra' e) := fun e ↦ by
    rw [← Term.subst_ofRenaming, Term.subst_comp, ha, ← Term.subst_comp, Term.subst_ofRenaming]
  cases a with
  | rel rel ts =>
    simp only [HAtom.subst, HAtom.rename]; congr 1; funext i; exact hT (ts i)
  | attest k rel ts =>
    simp only [HAtom.subst, HAtom.rename, hT k]; congr 1; funext i; exact hT (ts i)

mutual
  /-- Renaming-substitution commutation on `DFormula`. -/
  private lemma DFormula.rename_subst_comm {sig : Signature.{u}} {a₁ a₂ a₃ a₄ : List sig.SortId}
      (ra : Renaming a₂ a₄) (σa : Subst sig a₁ a₂)
      (ra' : Renaming a₁ a₃) (σa' : Subst sig a₃ a₄)
      (ha : (Subst.ofRenaming ra).comp σa = σa'.comp (Subst.ofRenaming ra')) :
      ∀ (d : DFormula sig a₁), (d.subst σa).rename ra = (d.rename ra').subst σa'
    | .atom a => by
      simp only [DFormula.subst, DFormula.rename, HAtom.rename_subst_comm ra σa ra' σa' ha a]
    | .imp g a => by
      simp only [DFormula.subst, DFormula.rename,
        GFormula.rename_subst_comm ra σa ra' σa' ha g,
        HAtom.rename_subst_comm ra σa ra' σa' ha a]
    | .all q d => by
      simp only [DFormula.subst, DFormula.rename,
        DFormula.rename_subst_comm _ _ _ _ (lift_rename_subst_sq q ra σa ra' σa' ha) d]
    | .and d₁ d₂ => by
      simp only [DFormula.subst, DFormula.rename,
        DFormula.rename_subst_comm ra σa ra' σa' ha d₁,
        DFormula.rename_subst_comm ra σa ra' σa' ha d₂]

  /-- Renaming-substitution commutation on `GFormula`. -/
  private lemma GFormula.rename_subst_comm {sig : Signature.{u}} {a₁ a₂ a₃ a₄ : List sig.SortId}
      (ra : Renaming a₂ a₄) (σa : Subst sig a₁ a₂)
      (ra' : Renaming a₁ a₃) (σa' : Subst sig a₃ a₄)
      (ha : (Subst.ofRenaming ra).comp σa = σa'.comp (Subst.ofRenaming ra')) :
      ∀ (g : GFormula sig a₁), (g.subst σa).rename ra = (g.rename ra').subst σa'
    | .atom a => by
      simp only [GFormula.subst, GFormula.rename, HAtom.rename_subst_comm ra σa ra' σa' ha a]
    | .and g₁ g₂ => by
      simp only [GFormula.subst, GFormula.rename,
        GFormula.rename_subst_comm ra σa ra' σa' ha g₁,
        GFormula.rename_subst_comm ra σa ra' σa' ha g₂]
    | .or g₁ g₂ => by
      simp only [GFormula.subst, GFormula.rename,
        GFormula.rename_subst_comm ra σa ra' σa' ha g₁,
        GFormula.rename_subst_comm ra σa ra' σa' ha g₂]
    | .ex q g => by
      simp only [GFormula.subst, GFormula.rename,
        GFormula.rename_subst_comm _ _ _ _ (lift_rename_subst_sq q ra σa ra' σa' ha) g]
    | .imp d g => by
      simp only [GFormula.subst, GFormula.rename,
        DFormula.rename_subst_comm ra σa ra' σa' ha d,
        GFormula.rename_subst_comm ra σa ra' σa' ha g]
    | .all q g => by
      simp only [GFormula.subst, GFormula.rename,
        GFormula.rename_subst_comm _ _ _ _ (lift_rename_subst_sq q ra σa ra' σa' ha) g]
end

/-- Renaming commutes with `subst0` on `DFormula`. -/
private lemma DFormula.rename_subst0 {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    {s : sig.SortId} (ρ : Renaming ctx ctx') (d : DFormula sig (s :: ctx))
    (t : Term sig ctx s) :
    (d.subst0 t).rename ρ = (d.rename (Renaming.lift s ρ)).subst0 (Term.rename ρ t) := by
  have hBase : (Subst.ofRenaming ρ).comp (Subst.single t) =
      (Subst.single (Term.rename ρ t)).comp (Subst.ofRenaming (Renaming.lift s ρ)) := by
    ext _ v
    cases v with
    | zero => exact Term.subst_ofRenaming ρ t
    | succ v => rfl
  exact DFormula.rename_subst_comm ρ (Subst.single t) (Renaming.lift s ρ)
    (Subst.single (Term.rename ρ t)) hBase d

/-- Renaming commutes with `subst0` on `GFormula`. -/
private lemma GFormula.rename_subst0 {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    {s : sig.SortId} (ρ : Renaming ctx ctx') (g : GFormula sig (s :: ctx))
    (t : Term sig ctx s) :
    (g.subst0 t).rename ρ = (g.rename (Renaming.lift s ρ)).subst0 (Term.rename ρ t) := by
  have hBase : (Subst.ofRenaming ρ).comp (Subst.single t) =
      (Subst.single (Term.rename ρ t)).comp (Subst.ofRenaming (Renaming.lift s ρ)) := by
    ext _ v
    cases v with
    | zero => exact Term.subst_ofRenaming ρ t
    | succ v => rfl
  exact GFormula.rename_subst_comm ρ (Subst.single t) (Renaming.lift s ρ)
    (Subst.single (Term.rename ρ t)) hBase g

mutual
  /-- Functorial renaming of uniform proofs. -/
  theorem UniformProof.rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') {P : List (DFormula sig ctx)} {g : GFormula sig ctx} :
      UniformProof sig P g → UniformProof sig (P.map (DFormula.rename ρ)) (g.rename ρ)
    | .backchain hmem hb =>
      .backchain (List.mem_map_of_mem hmem) (hb.rename ρ)
    | .andR h₁ h₂ => .andR (h₁.rename ρ) (h₂.rename ρ)
    | .orR1 h => .orR1 (h.rename ρ)
    | .orR2 h => .orR2 (h.rename ρ)
    | .exR t h =>
      .exR (Term.rename ρ t) (by rw [← GFormula.rename_subst0]; exact h.rename ρ)
    | .impR h => .impR (h.rename ρ)
    | .allR (s := s) h => by
      refine .allR ?_
      have hmap : List.map (DFormula.shift s) (List.map (DFormula.rename ρ) P) =
          List.map (DFormula.rename (Renaming.lift s ρ)) (List.map (DFormula.shift s) P) := by
        simp only [List.map_map]
        congr 1; funext d
        simp only [Function.comp_def, DFormula.shift, ← DFormula.rename_comp]
        congr 1
      rw [hmap]
      exact h.rename (Renaming.lift s ρ)

  /-- Functorial renaming of backchaining derivations. -/
  theorem Backchain.rename {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
      (ρ : Renaming ctx ctx') {P : List (DFormula sig ctx)} {d : DFormula sig ctx}
      {a : HAtom sig ctx} :
      Backchain sig P d a →
        Backchain sig (P.map (DFormula.rename ρ)) (d.rename ρ) (a.rename ρ)
    | .init a => .init (a.rename ρ)
    | .impL hg => .impL (hg.rename ρ)
    | .andL1 hb => .andL1 (hb.rename ρ)
    | .andL2 hb => .andL2 (hb.rename ρ)
    | .allL t hb =>
      .allL (Term.rename ρ t) (by rw [← DFormula.rename_subst0]; exact hb.rename ρ)
end

/-- Intuitionistic sequent calculus over Hereditary Harrop formulas (`main.tex:868`, Miller et al.
1991): standard cut-free intuitionistic sequent rules where `HAtom`s act as atoms. -/
inductive HHIntuitionisticDeriv (sig : Signature.{u}) :
    {ctx : List sig.SortId} → List (DFormula sig ctx) → GFormula sig ctx → Prop where
  /-- Identity on an atomic formula `a ∈ P`. -/
  | init {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {a : HAtom sig ctx} :
      DFormula.atom a ∈ P → HHIntuitionisticDeriv sig P (.atom a)
  /-- Left conjunction rule on `d₁ ∧ d₂ ∈ P`. -/
  | andL {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
      {d₁ d₂ : DFormula sig ctx} {g : GFormula sig ctx} :
      DFormula.and d₁ d₂ ∈ P →
      HHIntuitionisticDeriv sig (d₁ :: d₂ :: P) g →
      HHIntuitionisticDeriv sig P g
  /-- Left implication rule on `(g₀ ⇒ a) ∈ P`. -/
  | impL {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
      {g₀ : GFormula sig ctx} {a : HAtom sig ctx} {g : GFormula sig ctx} :
      DFormula.imp g₀ a ∈ P →
      HHIntuitionisticDeriv sig P g₀ →
      HHIntuitionisticDeriv sig (DFormula.atom a :: P) g →
      HHIntuitionisticDeriv sig P g
  /-- Left universal rule on `(∀ x : s, d) ∈ P`. -/
  | allL {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
      {d : DFormula sig (s :: ctx)} {g : GFormula sig ctx} (t : Term sig ctx s) :
      DFormula.all s d ∈ P →
      HHIntuitionisticDeriv sig (d.subst0 t :: P) g →
      HHIntuitionisticDeriv sig P g
  /-- Right conjunction rule. -/
  | andR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
      HHIntuitionisticDeriv sig P g₁ →
      HHIntuitionisticDeriv sig P g₂ →
      HHIntuitionisticDeriv sig P (.and g₁ g₂)
  /-- Right disjunction rule (left). -/
  | orR1 {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
      HHIntuitionisticDeriv sig P g₁ →
      HHIntuitionisticDeriv sig P (.or g₁ g₂)
  /-- Right disjunction rule (right). -/
  | orR2 {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {g₁ g₂ : GFormula sig ctx} :
      HHIntuitionisticDeriv sig P g₂ →
      HHIntuitionisticDeriv sig P (.or g₁ g₂)
  /-- Right existential rule. -/
  | exR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
      {g : GFormula sig (s :: ctx)} (t : Term sig ctx s) :
      HHIntuitionisticDeriv sig P (g.subst0 t) →
      HHIntuitionisticDeriv sig P (.ex s g)
  /-- Right implication rule. -/
  | impR {ctx : List sig.SortId} {P : List (DFormula sig ctx)}
      {d : DFormula sig ctx} {g : GFormula sig ctx} :
      HHIntuitionisticDeriv sig (d :: P) g →
      HHIntuitionisticDeriv sig P (.imp d g)
  /-- Right universal rule. -/
  | allR {ctx : List sig.SortId} {P : List (DFormula sig ctx)} {s : sig.SortId}
      {g : GFormula sig (s :: ctx)} :
      HHIntuitionisticDeriv sig (P.map (DFormula.shift s)) g →
      HHIntuitionisticDeriv sig P (.all s g)

mutual
  /-- Left conjunction permutation: `andL` is admissible in `UniformProof`. -/
  theorem UniformProof.andL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {g : GFormula sig ctx}
      (h : UniformProof sig P g) :
      ∀ {Q : List (DFormula sig ctx)} {d₁ d₂ : DFormula sig ctx},
        DFormula.and d₁ d₂ ∈ Q →
        (∀ x ∈ P, x = d₁ ∨ x = d₂ ∨ x ∈ Q) →
        UniformProof sig Q g := by
    intro Q d₁ d₂ hand hsub
    match h with
    | .backchain hmem hb =>
      have hb' := hb.andL_adm hand hsub
      rcases hsub _ hmem with rfl | rfl | hq
      · exact .backchain hand (.andL1 hb')
      · exact .backchain hand (.andL2 hb')
      · exact .backchain hq hb'
    | .andR h₁ h₂ => exact .andR (h₁.andL_adm hand hsub) (h₂.andL_adm hand hsub)
    | .orR1 h₁ => exact .orR1 (h₁.andL_adm hand hsub)
    | .orR2 h₂ => exact .orR2 (h₂.andL_adm hand hsub)
    | .exR t h₁ => exact .exR t (h₁.andL_adm hand hsub)
    | .impR h₁ =>
      refine .impR (h₁.andL_adm (List.mem_cons_of_mem _ hand) (fun x hx ↦ ?_))
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr (Or.inr List.mem_cons_self)
      · rcases hsub x hx' with rfl | rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hq))
    | .allR (s := s) h₁ =>
      refine .allR (h₁.andL_adm (List.mem_map_of_mem (f := DFormula.shift s) hand) (fun x hx ↦ ?_))
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases hsub y hy with rfl | rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.mem_map_of_mem hq))

  /-- Left conjunction permutation for `Backchain`. -/
  theorem Backchain.andL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {d : DFormula sig ctx} {a : HAtom sig ctx}
      (h : Backchain sig P d a) :
      ∀ {Q : List (DFormula sig ctx)} {d₁ d₂ : DFormula sig ctx},
        DFormula.and d₁ d₂ ∈ Q →
        (∀ x ∈ P, x = d₁ ∨ x = d₂ ∨ x ∈ Q) →
        Backchain sig Q d a := by
    intro Q d₁ d₂ hand hsub
    match h with
    | .init a => exact .init a
    | .impL hg => exact .impL (hg.andL_adm hand hsub)
    | .andL1 hb => exact .andL1 (hb.andL_adm hand hsub)
    | .andL2 hb => exact .andL2 (hb.andL_adm hand hsub)
    | .allL t hb => exact .allL t (hb.andL_adm hand hsub)
end

mutual
  /-- Left universal permutation: `allL` is admissible in `UniformProof`. -/
  theorem UniformProof.allL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {g : GFormula sig ctx}
      (h : UniformProof sig P g) :
      ∀ {Q : List (DFormula sig ctx)} {s : sig.SortId}
        {d : DFormula sig (s :: ctx)} (t : Term sig ctx s),
        DFormula.all s d ∈ Q →
        (∀ x ∈ P, x = d.subst0 t ∨ x ∈ Q) →
        UniformProof sig Q g := by
    intro Q s d t hall hsub
    match h with
    | .backchain hmem hb =>
      have hb' := hb.allL_adm t hall hsub
      rcases hsub _ hmem with rfl | hq
      · exact .backchain hall (.allL t hb')
      · exact .backchain hq hb'
    | .andR h₁ h₂ => exact .andR (h₁.allL_adm t hall hsub) (h₂.allL_adm t hall hsub)
    | .orR1 h₁ => exact .orR1 (h₁.allL_adm t hall hsub)
    | .orR2 h₂ => exact .orR2 (h₂.allL_adm t hall hsub)
    | .exR u h₁ => exact .exR u (h₁.allL_adm t hall hsub)
    | .impR h₁ =>
      refine .impR (h₁.allL_adm t (List.mem_cons_of_mem _ hall) (fun x hx ↦ ?_))
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · rcases hsub x hx' with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq)
    | .allR (s := q) h₁ =>
      refine .allR (h₁.allL_adm (Term.shift q t)
        (List.mem_map_of_mem (f := DFormula.shift q) hall) (fun x hx ↦ ?_))
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases hsub y hy with rfl | hq
      · exact Or.inl (DFormula.rename_subst0 (Renaming.shift q) d t)
      · exact Or.inr (List.mem_map_of_mem hq)

  /-- Left universal permutation for `Backchain`. -/
  theorem Backchain.allL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {d₀ : DFormula sig ctx} {a : HAtom sig ctx}
      (h : Backchain sig P d₀ a) :
      ∀ {Q : List (DFormula sig ctx)} {s : sig.SortId}
        {d : DFormula sig (s :: ctx)} (t : Term sig ctx s),
        DFormula.all s d ∈ Q →
        (∀ x ∈ P, x = d.subst0 t ∨ x ∈ Q) →
        Backchain sig Q d₀ a := by
    intro Q s d t hall hsub
    match h with
    | .init a => exact .init a
    | .impL hg => exact .impL (hg.allL_adm t hall hsub)
    | .andL1 hb => exact .andL1 (hb.allL_adm t hall hsub)
    | .andL2 hb => exact .andL2 (hb.allL_adm t hall hsub)
    | .allL u hb => exact .allL u (hb.allL_adm t hall hsub)
end

mutual
  /-- Left implication permutation: `impL` is admissible in `UniformProof`. -/
  theorem UniformProof.impL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {g : GFormula sig ctx}
      (h : UniformProof sig P g) :
      ∀ {Q : List (DFormula sig ctx)} {g₀ : GFormula sig ctx} {a₀ : HAtom sig ctx},
        DFormula.imp g₀ a₀ ∈ Q →
        UniformProof sig Q g₀ →
        (∀ x ∈ P, x = DFormula.atom a₀ ∨ x ∈ Q) →
        UniformProof sig Q g := by
    intro Q g₀ a₀ himp hg₀ hsub
    match h with
    | .backchain hmem hb =>
      rcases hsub _ hmem with rfl | hq
      · cases hb with
        | init _ => exact .backchain himp (.impL hg₀)
      · exact .backchain hq (hb.impL_adm himp hg₀ hsub)
    | .andR h₁ h₂ => exact .andR (h₁.impL_adm himp hg₀ hsub) (h₂.impL_adm himp hg₀ hsub)
    | .orR1 h₁ => exact .orR1 (h₁.impL_adm himp hg₀ hsub)
    | .orR2 h₂ => exact .orR2 (h₂.impL_adm himp hg₀ hsub)
    | .exR u h₁ => exact .exR u (h₁.impL_adm himp hg₀ hsub)
    | .impR h₁ =>
      refine .impR (h₁.impL_adm (List.mem_cons_of_mem _ himp)
        (hg₀.weaken (fun _ hx ↦ List.mem_cons_of_mem _ hx)) (fun x hx ↦ ?_))
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · rcases hsub x hx' with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq)
    | .allR (s := q) h₁ =>
      refine .allR (h₁.impL_adm (List.mem_map_of_mem (f := DFormula.shift q) himp)
        (hg₀.rename (Renaming.shift q)) (fun x hx ↦ ?_))
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases hsub y hy with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (List.mem_map_of_mem hq)

  /-- Left implication permutation for `Backchain`. -/
  theorem Backchain.impL_adm {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {d₀ : DFormula sig ctx} {a : HAtom sig ctx}
      (h : Backchain sig P d₀ a) :
      ∀ {Q : List (DFormula sig ctx)} {g₀ : GFormula sig ctx} {a₀ : HAtom sig ctx},
        DFormula.imp g₀ a₀ ∈ Q →
        UniformProof sig Q g₀ →
        (∀ x ∈ P, x = DFormula.atom a₀ ∨ x ∈ Q) →
        Backchain sig Q d₀ a := by
    intro Q g₀ a₀ himp hg₀ hsub
    match h with
    | .init a => exact .init a
    | .impL hg => exact .impL (hg.impL_adm himp hg₀ hsub)
    | .andL1 hb => exact .andL1 (hb.impL_adm himp hg₀ hsub)
    | .andL2 hb => exact .andL2 (hb.impL_adm himp hg₀ hsub)
    | .allL u hb => exact .allL u (hb.impL_adm himp hg₀ hsub)
end

mutual
  /-- Soundness of `UniformProof` into `HHIntuitionisticDeriv` (with context weakening). -/
  private theorem UniformProof.toHH {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {g : GFormula sig ctx}
      (h : UniformProof sig P g) :
      ∀ {Q : List (DFormula sig ctx)}, (∀ x ∈ P, x ∈ Q) → HHIntuitionisticDeriv sig Q g := by
    intro Q hsub
    match h with
    | .backchain hmem hb => exact hb.toHH hsub (hsub _ hmem)
    | .andR h₁ h₂ => exact .andR (h₁.toHH hsub) (h₂.toHH hsub)
    | .orR1 h₁ => exact .orR1 (h₁.toHH hsub)
    | .orR2 h₂ => exact .orR2 (h₂.toHH hsub)
    | .exR t h₁ => exact .exR t (h₁.toHH hsub)
    | .impR h₁ =>
      refine .impR (h₁.toHH (fun x hx ↦ ?_))
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx')
    | .allR h₁ =>
      refine .allR (h₁.toHH (fun x hx ↦ ?_))
      rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
      exact List.mem_map_of_mem (hsub d hd)

  /-- Soundness of `Backchain` into `HHIntuitionisticDeriv` (structurally recursive). -/
  private theorem Backchain.toHH {sig : Signature.{u}} {ctx : List sig.SortId}
      {P : List (DFormula sig ctx)} {d : DFormula sig ctx} {a : HAtom sig ctx}
      (hb : Backchain sig P d a) :
      ∀ {Q : List (DFormula sig ctx)}, (∀ x ∈ P, x ∈ Q) → d ∈ Q →
        HHIntuitionisticDeriv sig Q (.atom a) := by
    intro Q hsub hd
    match hb with
    | .init _ => exact .init hd
    | .impL hg => exact .impL hd (hg.toHH hsub) (.init List.mem_cons_self)
    | .andL1 hb' =>
      exact .andL hd (hb'.toHH (fun x hx ↦
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub x hx))) List.mem_cons_self)
    | .andL2 hb' =>
      exact .andL hd (hb'.toHH (fun x hx ↦
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub x hx)))
        (List.mem_cons_of_mem _ List.mem_cons_self))
    | .allL t hb' =>
      exact .allL t hd (hb'.toHH (fun x hx ↦ List.mem_cons_of_mem _ (hsub x hx))
        List.mem_cons_self)
end

/-- Miller–Nadathur–Pfenning–Scedrov (1991) completeness theorem (`main.tex:868`): hereditary
Harrop formulas form an abstract logic programming language — a goal `g` is intuitionistically
derivable from program `P` if and only if it admits a goal-directed uniform proof. -/
theorem hhIntuitionistic_iff_uniformProof {sig : Signature.{u}} {ctx : List sig.SortId}
    (P : List (DFormula sig ctx)) (g : GFormula sig ctx) :
    HHIntuitionisticDeriv sig P g ↔ UniformProof sig P g := by
  constructor
  · intro h
    induction h with
    | init hmem => exact .backchain hmem (.init _)
    | andL hmem _ ih =>
      refine ih.andL_adm hmem (fun x hx ↦ ?_)
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hx2)
    | impL hmem _ _ ih₀ ih₁ =>
      refine ih₁.impL_adm hmem ih₀ (fun x hx ↦ ?_)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr hx'
    | allL t hmem _ ih =>
      refine ih.allL_adm t hmem (fun x hx ↦ ?_)
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr hx'
    | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
    | orR1 _ ih => exact .orR1 ih
    | orR2 _ ih => exact .orR2 ih
    | exR t _ ih => exact .exR t ih
    | impR _ ih => exact .impR ih
    | allR _ ih => exact .allR ih
  · exact fun h ↦ h.toHH (fun _ hx ↦ hx)

/-! ### Three-Step Distributed Proof Search (`main.tex:573-579, 841-850`) -/

/-- A distributed proof-search obligation assigned to principal `owner`: prove closed goal `goal`
under local assumptions `extra` together with the distributed system's policies. -/
structure DistributedGoal (sig : Signature.{u}) (Principal : Type u) : Type u where
  /-- Principal currently responsible for solving the query. -/
  owner : Principal
  /-- Local hypothetical assumptions accumulated during search. -/
  extra : List (DFormula sig [])
  /-- Query formula to be discharged. -/
  goal : GFormula sig []

/-- Global union policy `⋃_{p ∈ principals} Γ(p)` of a distributed system (`main.tex:838`). -/
@[expose]
def globalPolicy {sig : Signature.{u}} {Principal : Type u}
    (principals : List Principal) (policy : Principal → List (DFormula sig [])) :
    List (DFormula sig []) :=
  principals.flatMap policy

/-- Single step of the three-action distributed proof-search transition system (`main.tex:841-845`):
(1) local decomposition of a query into subqueries,
(2) hand-off / delegation of a query from a supplicant to an authority, or
(3) reply with a verified partial uniform proof discharging the query. -/
inductive DistributedStep {sig : Signature.{u}} {Principal : Type u}
    (principals : List Principal) (policy : Principal → List (DFormula sig [])) :
    List (DistributedGoal sig Principal) → List (DistributedGoal sig Principal) → Prop where
  /-- Step (1a): decompose a conjunctive query `g₁ ∧ g₂` into two subqueries. -/
  | decomposeAnd {p : Principal} {E : List (DFormula sig [])} {g₁ g₂ : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy
        (⟨p, E, .and g₁ g₂⟩ :: rest) (⟨p, E, g₁⟩ :: ⟨p, E, g₂⟩ :: rest)
  /-- Step (1b): decompose a disjunctive query `g₁ ∨ g₂` into its left branch. -/
  | decomposeOrL {p : Principal} {E : List (DFormula sig [])} {g₁ g₂ : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy (⟨p, E, .or g₁ g₂⟩ :: rest) (⟨p, E, g₁⟩ :: rest)
  /-- Step (1c): decompose a disjunctive query `g₁ ∨ g₂` into its right branch. -/
  | decomposeOrR {p : Principal} {E : List (DFormula sig [])} {g₁ g₂ : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy (⟨p, E, .or g₁ g₂⟩ :: rest) (⟨p, E, g₂⟩ :: rest)
  /-- Step (1d): instantiate an existential query `∃ x, g` with term `t`. -/
  | decomposeEx {p : Principal} {E : List (DFormula sig [])} {s : sig.SortId}
      {g : GFormula sig [s]} (t : Term sig [] s)
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy (⟨p, E, .ex s g⟩ :: rest) (⟨p, E, g.subst0 t⟩ :: rest)
  /-- Step (1e): decompose a hypothetical query `d ⇒ g` by adding `d` to local assumptions. -/
  | decomposeImp {p : Principal} {E : List (DFormula sig [])}
      {d : DFormula sig []} {g : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy (⟨p, E, .imp d g⟩ :: rest) (⟨p, d :: E, g⟩ :: rest)
  /-- Step (1f): backchain locally on a definite clause `(g ⇒ a) ∈ E ++ Γ(p)` (`p ∈ principals`). -/
  | decomposeBackchain {p : Principal} {E : List (DFormula sig [])}
      {g : GFormula sig []} {a : HAtom sig []}
      {rest : List (DistributedGoal sig Principal)} :
      p ∈ principals →
      DFormula.imp g a ∈ E ++ policy p →
      DistributedStep principals policy (⟨p, E, .atom a⟩ :: rest) (⟨p, E, g⟩ :: rest)
  /-- Step (2): supplicant `p` sends its active query to authority `q`. -/
  | delegateQuery {p q : Principal} {E : List (DFormula sig [])} {g : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy (⟨p, E, g⟩ :: rest) (⟨q, E, g⟩ :: rest)
  /-- Step (3): authority `p ∈ principals` replies with a local uniform proof discharging `g`. -/
  | replyProof {p : Principal} {E : List (DFormula sig [])} {g : GFormula sig []}
      {rest : List (DistributedGoal sig Principal)} :
      p ∈ principals →
      UniformProof sig (E ++ policy p) g →
      DistributedStep principals policy (⟨p, E, g⟩ :: rest) rest

/-- Multi-step execution trace of distributed proof search (`main.tex:841-845`). -/
inductive DistributedTrace {sig : Signature.{u}} {Principal : Type u}
    (principals : List Principal) (policy : Principal → List (DFormula sig [])) :
    List (DistributedGoal sig Principal) → List (DistributedGoal sig Principal) → Prop where
  /-- Zero-step trace. -/
  | refl (S : List (DistributedGoal sig Principal)) : DistributedTrace principals policy S S
  /-- Prepend a single distributed proof-search step. -/
  | cons {S₁ S₂ S₃ : List (DistributedGoal sig Principal)} :
      DistributedStep principals policy S₁ S₂ →
      DistributedTrace principals policy S₂ S₃ →
      DistributedTrace principals policy S₁ S₃

/-- Soundness of a single distributed proof-search step: if every goal in the successor state `S₂`
is uniformly provable under the global policy, then every goal in `S₁` is uniformly provable. -/
theorem DistributedStep.sound {sig : Signature.{u}} {Principal : Type u}
    {principals : List Principal} {policy : Principal → List (DFormula sig [])}
    {S₁ S₂ : List (DistributedGoal sig Principal)}
    (step : DistributedStep principals policy S₁ S₂)
    (h₂ : ∀ g ∈ S₂, UniformProof sig (g.extra ++ globalPolicy principals policy) g.goal) :
    ∀ g ∈ S₁, UniformProof sig (g.extra ++ globalPolicy principals policy) g.goal := by
  have hpol : ∀ {p : Principal}, p ∈ principals →
      ∀ d ∈ policy p, d ∈ globalPolicy principals policy := fun {p} hp d hd ↦
    List.mem_flatMap.mpr ⟨p, hp, hd⟩
  cases step with
  | decomposeAnd =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .andR (h₂ _ List.mem_cons_self) (h₂ _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact h₂ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
  | decomposeOrL =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .orR1 (h₂ _ List.mem_cons_self)
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | decomposeOrR =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .orR2 (h₂ _ List.mem_cons_self)
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | decomposeEx t =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .exR t (h₂ _ List.mem_cons_self)
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | decomposeImp =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .impR (h₂ _ List.mem_cons_self)
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | @decomposeBackchain _ E g a _ hp hclause =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hmem : DFormula.imp g a ∈ E ++ globalPolicy principals policy := by
        rcases List.mem_append.mp hclause with hE | hP
        · exact List.mem_append_left _ hE
        · exact List.mem_append_right _ (hpol hp _ hP)
      exact .backchain hmem (.impL (h₂ _ List.mem_cons_self))
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | @delegateQuery _ q E g _ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h₂ ⟨q, E, g⟩ List.mem_cons_self
    · exact h₂ _ (List.mem_cons_of_mem _ hx')
  | replyProof hp hpf =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hpf.weaken (fun d hd ↦ by
        rcases List.mem_append.mp hd with hE | hP
        · exact List.mem_append_left _ hE
        · exact List.mem_append_right _ (hpol hp _ hP))
    · exact h₂ _ hx'

/-- Soundness of complete distributed proof search (`main.tex:573-579, 838-845`): any trace from a
single initial query `⟨p, [], g⟩` to the empty obligation list `[]` constructs a `UniformProof` of
`g` from the union policy `globalPolicy principals policy`. -/
theorem DistributedTrace.toUniformProof {sig : Signature.{u}} {Principal : Type u}
    {principals : List Principal} {policy : Principal → List (DFormula sig [])}
    {p : Principal} {g : GFormula sig []}
    (tr : DistributedTrace principals policy [⟨p, [], g⟩] []) :
    UniformProof sig (globalPolicy principals policy) g := by
  have hgo : ∀ {S₁ S₂ : List (DistributedGoal sig Principal)},
      DistributedTrace principals policy S₁ S₂ →
      (∀ x ∈ S₂, UniformProof sig (x.extra ++ globalPolicy principals policy) x.goal) →
      ∀ x ∈ S₁, UniformProof sig (x.extra ++ globalPolicy principals policy) x.goal := by
    intro S₁ S₂ t
    induction t with
    | refl _ => intro h; exact h
    | cons step _ ih => intro h; exact step.sound (ih h)
  exact hgo tr (fun _ h ↦ absurd h List.not_mem_nil) ⟨p, [], g⟩ List.mem_cons_self

/-- Cyberlogic soundness corollary of distributed proof search (`main.tex:838-845`). -/
theorem distributedTrace_sound {sig : Signature.{u}} {Principal : Type u}
    {principals : List Principal} {policy : Principal → List (DFormula sig [])}
    {p : Principal} {g : GFormula sig []}
    (tr : DistributedTrace principals policy [⟨p, [], g⟩] []) :
    Deriv sig ((globalPolicy principals policy).map DFormula.toFormula) g.toFormula :=
  tr.toUniformProof.toDeriv

end Papers.arxiv_2304_00060
