module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v1,
   https://arxiv.org/abs/2301.02125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.ConstraintSystems

/-!
# Intuitionistic Propositional Logic: Alphabet `J` and Single-Conclusion Calculus `LJ`

Formalization of the intuitionistic propositional alphabet `J`, coherent context equivalence,
Gentzen's single-conclusion sequent calculus `LJ`, and syntactic cut admissibility from
Section 6.1 of Gheorghiu and Pym, *Defining Logical Systems via Algebraic Constraints on Proofs*
(`arXiv:2301.02125v1`).

## Main declarations

- Intuitionistic alphabet and contexts: `IPLOp`, `IPLCtor`, `iplAlphabet`, `iplAnd`, `iplOr`,
  `iplImp`, `iplNeg`, `iplComma`, `iplSemi`, `iplEmpty`, `IPLContextEquiv`, `IsCommaContext`,
  `IsSemiContext`, `IsLJSuccedent`, `iplContextFormulas`.
- Single-conclusion sequent calculus `LJ` and syntactic cut admissibility: `LJProves`,
  `LJRule`, `ljCalculus`, `seqProves_ljCalculus_iff`, `LJProves.isLJSuccedent`,
  `LJProves.weaken_empty_succedent`, `LJProves.cut`.

## Source correspondence

- `main.tex` (, Figure 8
  ): `IPLOp`, `IPLCtor`, `iplAlphabet`, `IPLContextEquiv`, `IsCommaContext`,
  `IsSemiContext`, `IsLJSuccedent`, `LJProves`, `ljCalculus`, `LJProves.cut`.

## Formalization Notes

- None in the `LJ` presentation of Figure 8. Source discrepancies in the
  Boolean constraint systems `LK ⊕ B` and `LK⁺ ⊕ B` and in `LJ⁺` are documented and separated
  in `Papers.arxiv_2301_02125.IntuitionisticBool`, `IntuitionisticBoolPlus`, and
  `IntuitionisticLJPlus`.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v

/-! ### Intuitionistic Alphabet `J` and Coherent Context Equivalence -/

/-- Logical operators `{∧, ∨, →, ¬}` of the intuitionistic propositional alphabet. -/
inductive IPLOp : Type
  | and
  | or
  | imp
  | neg
  deriving DecidableEq

/-- Data constructors `{,, ;, ∅}` of the intuitionistic propositional alphabet. -/
inductive IPLCtor : Type
  | comma
  | semi
  | empty
  deriving DecidableEq

/-- Finiteness of `IPLOp`. -/
instance : Finite IPLOp :=
  Finite.of_equiv (Fin 4)
    { toFun := fun | 0 => .and | 1 => .or | 2 => .imp | 3 => .neg
      invFun := fun | .and => 0 | .or => 1 | .imp => 2 | .neg => 3
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
      right_inv := fun | .and | .or | .imp | .neg => rfl }

/-- Finiteness of `IPLCtor`. -/
instance : Finite IPLCtor :=
  Finite.of_equiv (Fin 3)
    { toFun := fun | 0 => .comma | 1 => .semi | 2 => .empty
      invFun := fun | .comma => 0 | .semi => 1 | .empty => 2
      left_inv := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
      right_inv := fun | .comma | .semi | .empty => rfl }

/-- Alphabet `J = ⟨A, {∧, ∨, →, ¬}, {,, ;, ∅}⟩` for intuitionistic propositional logic. -/
def iplAlphabet (A : Type u) : PropAlphabet.{u, 0, 0} where
  Atoms := A
  Ops := IPLOp
  opArity | .and | .or | .imp => 2 | .neg => 1
  Ctors := IPLCtor
  ctorArity | .comma | .semi => 2 | .empty => 0

/-- For countable atom types, `iplAlphabet A` is a standard propositional alphabet. -/
instance (A : Type u) [Countable A] : (iplAlphabet A).IsStandard where
  countable_atoms := ‹Countable A›
  finite_ops := inferInstanceAs (Finite IPLOp)
  finite_ctors := inferInstanceAs (Finite IPLCtor)

/-- Intuitionistic conjunction `φ ∧ ψ`. -/
def iplAnd {A : Type u} (φ ψ : PropExpr (iplAlphabet A)) : PropExpr (iplAlphabet A) :=
  .op .and (fun i => if i.val = 0 then φ else ψ)

/-- Intuitionistic disjunction `φ ∨ ψ`. -/
def iplOr {A : Type u} (φ ψ : PropExpr (iplAlphabet A)) : PropExpr (iplAlphabet A) :=
  .op .or (fun i => if i.val = 0 then φ else ψ)

/-- Intuitionistic implication `φ → ψ`. -/
def iplImp {A : Type u} (φ ψ : PropExpr (iplAlphabet A)) : PropExpr (iplAlphabet A) :=
  .op .imp (fun i => if i.val = 0 then φ else ψ)

/-- Intuitionistic negation `¬ φ`. -/
def iplNeg {A : Type u} (φ : PropExpr (iplAlphabet A)) : PropExpr (iplAlphabet A) :=
  .op .neg (fun _ => φ)

/-- Conjunctive (antecedent) context constructor `Γ , Δ`. -/
def iplComma {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) : PropContext (iplAlphabet A) :=
  .ctor .comma (fun i => if i.val = 0 then Γ else Δ)

/-- Disjunctive (succedent) context constructor `Γ ; Δ`. -/
def iplSemi {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) : PropContext (iplAlphabet A) :=
  .ctor .semi (fun i => if i.val = 0 then Γ else Δ)

/-- Empty `J`-context `∅`. -/
def iplEmpty {A : Type u} : PropContext (iplAlphabet A) :=
  .ctor .empty Fin.elim0

private theorem fin2_eq {α : Type*} (f : Fin 2 → α) :
    f = (fun i => if i.val = 0 then f ⟨0, Nat.zero_lt_two⟩ else f ⟨1, Nat.one_lt_two⟩) :=
  funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

private theorem fin2_inj {α : Type*} {a₁ b₁ a₂ b₂ : α}
    (h : (fun i : Fin 2 => if i.val = 0 then a₁ else b₁) =
         (fun i : Fin 2 => if i.val = 0 then a₂ else b₂)) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨congrFun h ⟨0, Nat.zero_lt_two⟩, congrFun h ⟨1, Nat.one_lt_two⟩⟩

@[simp] theorem iplAnd_inj {A : Type u} {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplAlphabet A)} :
    iplAnd φ₁ ψ₁ = iplAnd φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h => by injection h with _ ha; exact fin2_inj ha, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

@[simp] theorem iplOr_inj {A : Type u} {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplAlphabet A)} :
    iplOr φ₁ ψ₁ = iplOr φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h => by injection h with _ ha; exact fin2_inj ha, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

@[simp] theorem iplImp_inj {A : Type u} {φ₁ ψ₁ φ₂ ψ₂ : PropExpr (iplAlphabet A)} :
    iplImp φ₁ ψ₁ = iplImp φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ :=
  ⟨fun h => by injection h with _ ha; exact fin2_inj ha, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

@[simp] theorem iplNeg_inj {A : Type u} {φ₁ φ₂ : PropExpr (iplAlphabet A)} :
    iplNeg φ₁ = iplNeg φ₂ ↔ φ₁ = φ₂ :=
  ⟨fun h => by injection h with _ ha; exact congrFun ha ⟨0, Nat.zero_lt_one⟩, fun h => by rw [h]⟩

@[simp] theorem iplComma_inj {A : Type u} {Γ₁ Δ₁ Γ₂ Δ₂ : PropContext (iplAlphabet A)} :
    iplComma Γ₁ Δ₁ = iplComma Γ₂ Δ₂ ↔ Γ₁ = Γ₂ ∧ Δ₁ = Δ₂ :=
  ⟨fun h => by injection h with _ ha; exact fin2_inj ha, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

@[simp] theorem iplSemi_inj {A : Type u} {Γ₁ Δ₁ Γ₂ Δ₂ : PropContext (iplAlphabet A)} :
    iplSemi Γ₁ Δ₁ = iplSemi Γ₂ Δ₂ ↔ Γ₁ = Γ₂ ∧ Δ₁ = Δ₂ :=
  ⟨fun h => by injection h with _ ha; exact fin2_inj ha, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩

/-- Coherent equivalence on `J`-contexts generated by commutative monoid equations for `,` and `;`
with common unit `∅`. -/
inductive IPLContextEquiv {A : Type u} :
    PropContext (iplAlphabet A) → PropContext (iplAlphabet A) → Prop where
  | refl (Γ : PropContext (iplAlphabet A)) : IPLContextEquiv Γ Γ
  | symm {Γ Δ : PropContext (iplAlphabet A)} : IPLContextEquiv Γ Δ → IPLContextEquiv Δ Γ
  | trans {Γ Δ Θ : PropContext (iplAlphabet A)} :
      IPLContextEquiv Γ Δ → IPLContextEquiv Δ Θ → IPLContextEquiv Γ Θ
  | comma_congr {Γ₁ Γ₂ Δ₁ Δ₂ : PropContext (iplAlphabet A)} :
      IPLContextEquiv Γ₁ Γ₂ → IPLContextEquiv Δ₁ Δ₂ →
        IPLContextEquiv (iplComma Γ₁ Δ₁) (iplComma Γ₂ Δ₂)
  | semi_congr {Γ₁ Γ₂ Δ₁ Δ₂ : PropContext (iplAlphabet A)} :
      IPLContextEquiv Γ₁ Γ₂ → IPLContextEquiv Δ₁ Δ₂ →
        IPLContextEquiv (iplSemi Γ₁ Δ₁) (iplSemi Γ₂ Δ₂)
  | comma_assoc (Γ Δ Θ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplComma (iplComma Γ Δ) Θ) (iplComma Γ (iplComma Δ Θ))
  | comma_comm (Γ Δ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplComma Γ Δ) (iplComma Δ Γ)
  | comma_empty_left (Γ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplComma iplEmpty Γ) Γ
  | comma_empty_right (Γ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplComma Γ iplEmpty) Γ
  | semi_assoc (Γ Δ Θ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplSemi (iplSemi Γ Δ) Θ) (iplSemi Γ (iplSemi Δ Θ))
  | semi_comm (Γ Δ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplSemi Γ Δ) (iplSemi Δ Γ)
  | semi_empty_left (Γ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplSemi iplEmpty Γ) Γ
  | semi_empty_right (Γ : PropContext (iplAlphabet A)) :
      IPLContextEquiv (iplSemi Γ iplEmpty) Γ

/-- Equivalence instance for `IPLContextEquiv`. -/
theorem iplContextEquiv_equivalence (A : Type u) : Equivalence (@IPLContextEquiv A) :=
  ⟨IPLContextEquiv.refl, IPLContextEquiv.symm, IPLContextEquiv.trans⟩

/-- Predicate characterizing contexts built exclusively from formulas, `,`, and `∅`. -/
inductive IsCommaContext {A : Type u} : PropContext (iplAlphabet A) → Prop where
  | form (φ : PropExpr (iplAlphabet A)) : IsCommaContext (.form φ)
  | empty : IsCommaContext iplEmpty
  | comma {Γ Δ : PropContext (iplAlphabet A)} :
      IsCommaContext Γ → IsCommaContext Δ → IsCommaContext (iplComma Γ Δ)

/-- Predicate characterizing contexts built exclusively from formulas, `;`, and `∅`. -/
inductive IsSemiContext {A : Type u} : PropContext (iplAlphabet A) → Prop where
  | form (φ : PropExpr (iplAlphabet A)) : IsSemiContext (.form φ)
  | empty : IsSemiContext iplEmpty
  | semi {Γ Δ : PropContext (iplAlphabet A)} :
      IsSemiContext Γ → IsSemiContext Δ → IsSemiContext (iplSemi Γ Δ)

/-- Predicate characterizing valid `LJ` succedents: either a single formula `φ` or `∅`. -/
def IsLJSuccedent {A : Type u} (Δ : PropContext (iplAlphabet A)) : Prop :=
  (∃ φ : PropExpr (iplAlphabet A), Δ = .form φ) ∨ Δ = iplEmpty

@[simp] theorem isLJSuccedent_form {A : Type u} (φ : PropExpr (iplAlphabet A)) :
    IsLJSuccedent (.form φ) := Or.inl ⟨φ, rfl⟩

@[simp] theorem isLJSuccedent_empty {A : Type u} :
    IsLJSuccedent (iplEmpty (A := A)) := Or.inr rfl

theorem IsLJSuccedent.isSemiContext {A : Type u} {Δ : PropContext (iplAlphabet A)}
    (h : IsLJSuccedent Δ) : IsSemiContext Δ := by
  rcases h with ⟨φ, rfl⟩ | rfl
  · exact .form φ
  · exact .empty

/-! ### Single-Conclusion Sequent Calculus `LJ` -/

/-- Provability in Gentzen's single-conclusion intuitionistic sequent calculus `LJ`. -/
inductive LJProves {A : Type u} :
    PropContext (iplAlphabet A) → PropContext (iplAlphabet A) → Prop where
  | ax (φ : PropExpr (iplAlphabet A)) : LJProves (.form φ) (.form φ)
  | wL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      IsLJSuccedent Δ → LJProves Γ Δ → LJProves (iplComma (.form φ) Γ) Δ
  | wR (φ : PropExpr (iplAlphabet A)) {Γ : PropContext (iplAlphabet A)} :
      LJProves Γ iplEmpty → LJProves Γ (.form φ)
  | cL (φ : PropExpr (iplAlphabet A)) {Γ Δ : PropContext (iplAlphabet A)} :
      IsLJSuccedent Δ → LJProves (iplComma (.form φ) (iplComma (.form φ) Γ)) Δ →
        LJProves (iplComma (.form φ) Γ) Δ
  | exch {Γ Γ' Δ Δ' : PropContext (iplAlphabet A)} :
      IsLJSuccedent Δ → IPLContextEquiv Γ Γ' → IPLContextEquiv Δ Δ' →
        LJProves Γ' Δ' → LJProves Γ Δ
  | andR {Γ : PropContext (iplAlphabet A)} {φ ψ : PropExpr (iplAlphabet A)} :
      LJProves Γ (.form φ) → LJProves Γ (.form ψ) → LJProves Γ (.form (iplAnd φ ψ))
  | andL1 {Γ Δ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      IsLJSuccedent Δ → LJProves (iplComma (.form φ) Γ) Δ →
        LJProves (iplComma (.form (iplAnd φ ψ)) Γ) Δ
  | andL2 {Γ Δ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      IsLJSuccedent Δ → LJProves (iplComma (.form ψ) Γ) Δ →
        LJProves (iplComma (.form (iplAnd φ ψ)) Γ) Δ
  | negR {Γ : PropContext (iplAlphabet A)} (φ : PropExpr (iplAlphabet A)) :
      LJProves (iplComma (.form φ) Γ) iplEmpty → LJProves Γ (.form (iplNeg φ))
  | orL {Γ Δ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      IsLJSuccedent Δ → LJProves (iplComma (.form φ) Γ) Δ →
        LJProves (iplComma (.form ψ) Γ) Δ → LJProves (iplComma (.form (iplOr φ ψ)) Γ) Δ
  | orR1 {Γ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      LJProves Γ (.form φ) → LJProves Γ (.form (iplOr φ ψ))
  | orR2 {Γ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      LJProves Γ (.form ψ) → LJProves Γ (.form (iplOr φ ψ))
  | negL {Γ : PropContext (iplAlphabet A)} (φ : PropExpr (iplAlphabet A)) :
      LJProves Γ (.form φ) → LJProves (iplComma (.form (iplNeg φ)) Γ) iplEmpty
  | impR {Γ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      LJProves (iplComma (.form φ) Γ) (.form ψ) → LJProves Γ (.form (iplImp φ ψ))
  | impL {Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)} (φ ψ : PropExpr (iplAlphabet A)) :
      IsLJSuccedent Δ → LJProves Γ₁ (.form φ) → LJProves (iplComma (.form ψ) Γ₂) Δ →
        LJProves (iplComma (.form (iplImp φ ψ)) (iplComma Γ₁ Γ₂)) Δ

/-- Every `LJ`-provable sequent has an `LJ` succedent (either a single formula or `∅`). -/
theorem LJProves.isLJSuccedent {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ Δ) : IsLJSuccedent Δ := by
  cases h <;> first | assumption | simp

/-- Empty-succedent weakening in `LJ`: from `Γ ▷ ∅` one derives `Γ ▷ Δ` for any `LJ` succedent
`Δ`. -/
theorem LJProves.weaken_empty_succedent {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ iplEmpty) (hΔ : IsLJSuccedent Δ) : LJProves Γ Δ := by
  rcases hΔ with ⟨φ, rfl⟩ | rfl
  · exact .wR φ h
  · exact h

/-- Rule relation of `LJ` on `PropSequent (iplAlphabet A)`. -/
inductive LJRule (A : Type u) : SeqRule (PropSequent (iplAlphabet A)) where
  | ax (φ : PropExpr (iplAlphabet A)) : LJRule A (.form φ, .form φ) []
  | wL (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form φ) Γ, Δ) [(Γ, Δ)]
  | wR (φ : PropExpr (iplAlphabet A)) (Γ : PropContext (iplAlphabet A)) :
      LJRule A (Γ, .form φ) [(Γ, iplEmpty)]
  | cL (φ : PropExpr (iplAlphabet A)) (Γ Δ : PropContext (iplAlphabet A)) (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form φ) Γ, Δ) [(iplComma (.form φ) (iplComma (.form φ) Γ), Δ)]
  | exch (Γ Γ' Δ Δ' : PropContext (iplAlphabet A)) (hΔ : IsLJSuccedent Δ)
      (hΓ : IPLContextEquiv Γ Γ') (hΔe : IPLContextEquiv Δ Δ') :
      LJRule A (Γ, Δ) [(Γ', Δ')]
  | andR (Γ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) :
      LJRule A (Γ, .form (iplAnd φ ψ)) [(Γ, .form φ), (Γ, .form ψ)]
  | andL1 (Γ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A))
      (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form (iplAnd φ ψ)) Γ, Δ) [(iplComma (.form φ) Γ, Δ)]
  | andL2 (Γ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A))
      (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form (iplAnd φ ψ)) Γ, Δ) [(iplComma (.form ψ) Γ, Δ)]
  | negR (Γ : PropContext (iplAlphabet A)) (φ : PropExpr (iplAlphabet A)) :
      LJRule A (Γ, .form (iplNeg φ)) [(iplComma (.form φ) Γ, iplEmpty)]
  | orL (Γ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A))
      (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form (iplOr φ ψ)) Γ, Δ)
        [(iplComma (.form φ) Γ, Δ), (iplComma (.form ψ) Γ, Δ)]
  | orR1 (Γ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) :
      LJRule A (Γ, .form (iplOr φ ψ)) [(Γ, .form φ)]
  | orR2 (Γ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) :
      LJRule A (Γ, .form (iplOr φ ψ)) [(Γ, .form ψ)]
  | negL (Γ : PropContext (iplAlphabet A)) (φ : PropExpr (iplAlphabet A)) :
      LJRule A (iplComma (.form (iplNeg φ)) Γ, iplEmpty) [(Γ, .form φ)]
  | impR (Γ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A)) :
      LJRule A (Γ, .form (iplImp φ ψ)) [(iplComma (.form φ) Γ, .form ψ)]
  | impL (Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)) (φ ψ : PropExpr (iplAlphabet A))
      (hΔ : IsLJSuccedent Δ) :
      LJRule A (iplComma (.form (iplImp φ ψ)) (iplComma Γ₁ Γ₂), Δ)
        [(Γ₁, .form φ), (iplComma (.form ψ) Γ₂, Δ)]

/-- Sequent calculus `LJ` over `iplAlphabet A` packaged as a `SeqCalculus`. -/
def ljCalculus (A : Type u) [Nonempty A] : SeqCalculus (PropSequent (iplAlphabet A)) where
  rules := {LJRule A}
  hasAxiom :=
    let p := Classical.arbitrary A
    ⟨LJRule A, rfl, ⟨(.form (.atom p), .form (.atom p)), .ax (.atom p)⟩⟩

private theorem seqTree_single_root {S : Type*} {ts : List (SeqTree S)} {p : S}
    (hm : ts.map SeqTree.root = [p]) : ∃ t₁, ts = [t₁] ∧ t₁.root = p := by
  rcases ts with _ | ⟨t₁, _ | _⟩
  · cases hm
  · injection hm with h1; exact ⟨t₁, rfl, h1⟩
  · injection hm with _ h2; cases h2

private theorem seqTree_pair_root {S : Type*} {ts : List (SeqTree S)} {p₁ p₂ : S}
    (hm : ts.map SeqTree.root = [p₁, p₂]) :
    ∃ t₁ t₂, ts = [t₁, t₂] ∧ t₁.root = p₁ ∧ t₂.root = p₂ := by
  rcases ts with _ | ⟨t₁, _ | ⟨t₂, _ | _⟩⟩
  · cases hm
  · injection hm with _ h2; cases h2
  · injection hm with h1 h2; injection h2 with h21; exact ⟨t₁, t₂, rfl, h1, h21⟩
  · injection hm with _ h2; injection h2 with _ h3; cases h3

private theorem isSeqProof_step0 {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s : S} (happ : r s []) : SeqProves L s :=
  ⟨.node s [], rfl, .step r hr happ (fun _ h => absurd h List.not_mem_nil)⟩

private theorem isSeqProof_step1 {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s p₁ : S} (happ : r s [p₁]) (h₁ : SeqProves L p₁) : SeqProves L s := by
  rcases h₁ with ⟨t₁, hr₁, hp₁⟩
  refine ⟨.node s [t₁], rfl, .step r hr ?_ ?_⟩
  · simpa only [List.map_cons, List.map_nil, hr₁] using happ
  · intro t ht; rcases List.mem_singleton.mp ht with rfl; exact hp₁

private theorem isSeqProof_step2 {S : Type*} {L : SeqCalculus S} {r : SeqRule S}
    (hr : r ∈ L.rules) {s p₁ p₂ : S} (happ : r s [p₁, p₂])
    (h₁ : SeqProves L p₁) (h₂ : SeqProves L p₂) : SeqProves L s := by
  rcases h₁ with ⟨t₁, hr₁, hp₁⟩; rcases h₂ with ⟨t₂, hr₂, hp₂⟩
  refine ⟨.node s [t₁, t₂], rfl, .step r hr ?_ ?_⟩
  · simpa only [List.map_cons, List.map_nil, hr₁, hr₂] using happ
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hp₁
    · rcases List.mem_singleton.mp ht' with rfl; exact hp₂

/-- Tree-based provability in `ljCalculus A` coincides with `LJProves`. -/
theorem seqProves_ljCalculus_iff {A : Type u} [Nonempty A]
    (Γ Δ : PropContext (iplAlphabet A)) :
    SeqProves (ljCalculus A) (Γ, Δ) ↔ LJProves Γ Δ := by
  constructor
  · rintro ⟨t, hroot, hproof⟩
    have hrec : ∀ t', IsSeqProof (ljCalculus A) t' → LJProves t'.root.1 t'.root.2 := by
      intro t' hp
      induction hp with
      | @step s ts r hr happ _ ih =>
          rw [ljCalculus, Set.mem_singleton_iff] at hr; subst hr
          have h1 {p : PropSequent (iplAlphabet A)} (hm : ts.map SeqTree.root = [p]) :
              LJProves p.1 p.2 := by
            rcases seqTree_single_root hm with ⟨t₁, rfl, hr₁⟩
            exact hr₁ ▸ ih t₁ (List.mem_singleton.mpr rfl)
          have h2 {p₁ p₂ : PropSequent (iplAlphabet A)} (hm : ts.map SeqTree.root = [p₁, p₂]) :
              LJProves p₁.1 p₁.2 ∧ LJProves p₂.1 p₂.2 := by
            rcases seqTree_pair_root hm with ⟨t₁, t₂, rfl, hr₁, hr₂⟩
            exact ⟨hr₁ ▸ ih t₁ (List.mem_cons_self ..),
              hr₂ ▸ ih t₂ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩
          generalize hm : ts.map SeqTree.root = ps at happ
          cases happ with
          | ax φ => exact .ax φ
          | wL φ _ _ hΔ => exact .wL φ hΔ (h1 hm)
          | wR φ _ => exact .wR φ (h1 hm)
          | cL φ _ _ hΔ => exact .cL φ hΔ (h1 hm)
          | exch _ _ _ _ hΔ hΓ hΔe => exact .exch hΔ hΓ hΔe (h1 hm)
          | andR _ _ _ => exact .andR (h2 hm).1 (h2 hm).2
          | andL1 _ _ φ ψ hΔ => exact .andL1 φ ψ hΔ (h1 hm)
          | andL2 _ _ φ ψ hΔ => exact .andL2 φ ψ hΔ (h1 hm)
          | negR _ φ => exact .negR φ (h1 hm)
          | orL _ _ φ ψ hΔ => exact .orL φ ψ hΔ (h2 hm).1 (h2 hm).2
          | orR1 _ φ ψ => exact .orR1 φ ψ (h1 hm)
          | orR2 _ φ ψ => exact .orR2 φ ψ (h1 hm)
          | negL _ φ => exact .negL φ (h1 hm)
          | impR _ φ ψ => exact .impR φ ψ (h1 hm)
          | impL _ _ _ φ ψ hΔ => exact .impL φ ψ hΔ (h2 hm).1 (h2 hm).2
    have h := hrec t hproof; rwa [hroot] at h
  · intro hp
    have hm : LJRule A ∈ (ljCalculus A).rules := Set.mem_singleton _
    induction hp with
    | ax φ => exact isSeqProof_step0 hm (.ax φ)
    | wL φ hΔ _ ih => exact isSeqProof_step1 hm (.wL φ _ _ hΔ) ih
    | wR φ _ ih => exact isSeqProof_step1 hm (.wR φ _) ih
    | cL φ hΔ _ ih => exact isSeqProof_step1 hm (.cL φ _ _ hΔ) ih
    | exch hΔ hΓ hΔe _ ih => exact isSeqProof_step1 hm (.exch _ _ _ _ hΔ hΓ hΔe) ih
    | andR _ _ ih₁ ih₂ => exact isSeqProof_step2 hm (.andR _ _ _) ih₁ ih₂
    | andL1 φ ψ hΔ _ ih => exact isSeqProof_step1 hm (.andL1 _ _ φ ψ hΔ) ih
    | andL2 φ ψ hΔ _ ih => exact isSeqProof_step1 hm (.andL2 _ _ φ ψ hΔ) ih
    | negR φ _ ih => exact isSeqProof_step1 hm (.negR _ φ) ih
    | orL φ ψ hΔ _ _ ih₁ ih₂ => exact isSeqProof_step2 hm (.orL _ _ φ ψ hΔ) ih₁ ih₂
    | orR1 φ ψ _ ih => exact isSeqProof_step1 hm (.orR1 _ φ ψ) ih
    | orR2 φ ψ _ ih => exact isSeqProof_step1 hm (.orR2 _ φ ψ) ih
    | negL φ _ ih => exact isSeqProof_step1 hm (.negL _ φ) ih
    | impR φ ψ _ ih => exact isSeqProof_step1 hm (.impR _ φ ψ) ih
    | impL φ ψ hΔ _ _ ih₁ ih₂ => exact isSeqProof_step2 hm (.impL _ _ _ φ ψ hΔ) ih₁ ih₂

/-! ### Context Normalization and Syntactic Cut Admissibility for `LJ` -/

/-- Ordered list of formulas occurring in a `J`-context (ignoring `∅`). -/
def iplContextFormulas {A : Type u} :
    PropContext (iplAlphabet A) → List (PropExpr (iplAlphabet A))
  | .form φ => [φ]
  | .ctor .empty _ => []
  | .ctor .comma args =>
      iplContextFormulas (args ⟨0, Nat.zero_lt_two⟩) ++
        iplContextFormulas (args ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi args =>
      iplContextFormulas (args ⟨0, Nat.zero_lt_two⟩) ++
        iplContextFormulas (args ⟨1, Nat.one_lt_two⟩)

@[simp] theorem iplContextFormulas_form {A : Type u} (φ : PropExpr (iplAlphabet A)) :
    iplContextFormulas (.form φ) = [φ] := rfl
@[simp] theorem iplContextFormulas_empty {A : Type u} :
    iplContextFormulas (iplEmpty (A := A)) = [] := rfl
@[simp] theorem iplContextFormulas_comma {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) :
    iplContextFormulas (iplComma Γ Δ) = iplContextFormulas Γ ++ iplContextFormulas Δ := rfl
@[simp] theorem iplContextFormulas_semi {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) :
    iplContextFormulas (iplSemi Γ Δ) = iplContextFormulas Γ ++ iplContextFormulas Δ := rfl

private theorem list_isEmpty_append {α : Type*} (l₁ l₂ : List α) :
    (l₁ ++ l₂).isEmpty = (l₁.isEmpty && l₂.isEmpty) := by cases l₁ <;> rfl

private def isCommaEquivBool {A : Type u} : PropContext (iplAlphabet A) → Bool
  | .form _ | .ctor .empty _ => true
  | .ctor .comma args =>
      isCommaEquivBool (args ⟨0, Nat.zero_lt_two⟩) &&
        isCommaEquivBool (args ⟨1, Nat.one_lt_two⟩)
  | .ctor .semi args =>
      isCommaEquivBool (args ⟨0, Nat.zero_lt_two⟩) &&
        isCommaEquivBool (args ⟨1, Nat.one_lt_two⟩) &&
        ((iplContextFormulas (args ⟨0, Nat.zero_lt_two⟩)).isEmpty ||
          (iplContextFormulas (args ⟨1, Nat.one_lt_two⟩)).isEmpty)

private theorem isCommaEquivBool_comma {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) :
    isCommaEquivBool (iplComma Γ Δ) = (isCommaEquivBool Γ && isCommaEquivBool Δ) := rfl

private theorem isCommaEquivBool_semi {A : Type u} (Γ Δ : PropContext (iplAlphabet A)) :
    isCommaEquivBool (iplSemi Γ Δ) =
      (isCommaEquivBool Γ && isCommaEquivBool Δ &&
        ((iplContextFormulas Γ).isEmpty || (iplContextFormulas Δ).isEmpty)) := rfl

private theorem iplContextEquiv_perm_and_comma {A : Type u}
    {Γ Δ : PropContext (iplAlphabet A)} (h : IPLContextEquiv Γ Δ) :
    (iplContextFormulas Γ).Perm (iplContextFormulas Δ) ∧
      isCommaEquivBool Γ = isCommaEquivBool Δ := by
  induction h with
  | refl => exact ⟨.refl _, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | comma_congr _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.append ih₂.1, by simp only [isCommaEquivBool_comma, ih₁.2, ih₂.2]⟩
  | semi_congr _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.append ih₂.1, by
        simp only [isCommaEquivBool_semi, ih₁.2, ih₂.2,
          List.Perm.isEmpty_eq ih₁.1, List.Perm.isEmpty_eq ih₂.1]⟩
  | comma_assoc =>
      exact ⟨by simp only [iplContextFormulas_comma, List.append_assoc]; exact .refl _,
        by simp only [isCommaEquivBool_comma, Bool.and_assoc]⟩
  | comma_comm =>
      exact ⟨List.perm_append_comm, by simp only [isCommaEquivBool_comma, Bool.and_comm]⟩
  | comma_empty_left => exact ⟨.refl _, Bool.true_and _⟩
  | comma_empty_right =>
      exact ⟨by simp only [iplContextFormulas_comma, iplContextFormulas_empty, List.append_nil]
                exact .refl _, Bool.and_true _⟩
  | semi_assoc Γ₁ Δ₁ Θ₁ =>
      refine ⟨by simp only [iplContextFormulas_semi, List.append_assoc]; exact .refl _, ?_⟩
      simp only [isCommaEquivBool_semi, iplContextFormulas_semi, list_isEmpty_append]
      cases isCommaEquivBool Γ₁ <;> cases isCommaEquivBool Δ₁ <;> cases isCommaEquivBool Θ₁ <;>
        cases (iplContextFormulas Γ₁).isEmpty <;> cases (iplContextFormulas Δ₁).isEmpty <;>
        cases (iplContextFormulas Θ₁).isEmpty <;> rfl
  | semi_comm Γ₁ _ =>
      exact ⟨List.perm_append_comm, by
        simp only [isCommaEquivBool_semi, Bool.and_comm (isCommaEquivBool Γ₁), Bool.or_comm]⟩
  | semi_empty_left Γ₁ =>
      exact ⟨.refl _, by
        simp only [isCommaEquivBool_semi, iplContextFormulas_empty, List.isEmpty_nil,
          Bool.true_or, Bool.and_true]
        exact Bool.true_and _⟩
  | semi_empty_right Γ₁ =>
      exact ⟨by simp only [iplContextFormulas_semi, iplContextFormulas_empty, List.append_nil]
                exact .refl _, by
        simp only [isCommaEquivBool_semi, iplContextFormulas_empty, List.isEmpty_nil,
          Bool.or_true, Bool.and_true]
        exact Bool.and_true _⟩

private theorem ljProves_isCommaEquivBool {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ Δ) : isCommaEquivBool Γ = true := by
  induction h with
  | ax => rfl
  | wR _ _ ih | andR _ _ ih _ | orR1 _ _ _ ih | orR2 _ _ _ ih => exact ih
  | wL _ _ _ ih | negL _ _ ih => exact (Bool.true_and _).trans ih
  | cL _ _ _ ih | andL1 _ _ _ _ ih | andL2 _ _ _ _ ih | orL _ _ _ _ _ ih _ => exact ih
  | negR _ _ ih | impR _ _ _ ih => exact (Bool.true_and _).symm.trans ih
  | exch _ hΓ _ _ ih => rwa [(iplContextEquiv_perm_and_comma hΓ).2]
  | @impL _ Γ₂ _ _ _ _ _ _ ih₁ ih₂ =>
      have h₂ : isCommaEquivBool Γ₂ = true := by
        rw [isCommaEquivBool_comma] at ih₂
        exact (Bool.true_and _).symm.trans ih₂
      rw [isCommaEquivBool_comma, isCommaEquivBool_comma, ih₁, h₂]; rfl

private def commaOfList {A : Type u} :
    List (PropExpr (iplAlphabet A)) → PropContext (iplAlphabet A)
  | [] => iplEmpty
  | φ :: L => iplComma (.form φ) (commaOfList L)

private theorem iplContextEquiv_empty_of_nil {A : Type u} {Γ : PropContext (iplAlphabet A)}
    (h : iplContextFormulas Γ = []) : IPLContextEquiv Γ iplEmpty := by
  induction Γ with
  | form => cases h
  | ctor c args ih =>
      cases c with
      | empty =>
          have : args = Fin.elim0 := funext fun i => Fin.elim0 i
          rw [this]; exact .refl iplEmpty
      | comma =>
          have h' := List.append_eq_nil_iff.mp h
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.comma args =
              iplComma (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.comma) (fin2_eq args)
          rw [heq]
          exact .trans (.comma_congr (ih _ h'.1) (ih _ h'.2)) (.comma_empty_left iplEmpty)
      | semi =>
          have h' := List.append_eq_nil_iff.mp h
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.semi args =
              iplSemi (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.semi) (fin2_eq args)
          rw [heq]
          exact .trans (.semi_congr (ih _ h'.1) (ih _ h'.2)) (.semi_empty_left iplEmpty)

private theorem iplContextEquiv_commaOfList_append {A : Type u}
    (L₁ L₂ : List (PropExpr (iplAlphabet A))) :
    IPLContextEquiv (iplComma (commaOfList L₁) (commaOfList L₂)) (commaOfList (L₁ ++ L₂)) := by
  induction L₁ with
  | nil => exact .comma_empty_left _
  | cons φ _ ih => exact .trans (.comma_assoc (.form φ) _ _) (.comma_congr (.refl _) ih)

private theorem iplContextEquiv_commaOfList_perm {A : Type u}
    {L₁ L₂ : List (PropExpr (iplAlphabet A))} (hp : L₁.Perm L₂) :
    IPLContextEquiv (commaOfList L₁) (commaOfList L₂) := by
  induction hp with
  | nil => exact .refl _
  | cons _ _ ih => exact .comma_congr (.refl _) ih
  | swap φ ψ L =>
      exact .trans (.symm (.comma_assoc (.form ψ) (.form φ) (commaOfList L)))
        (.trans (.comma_congr (.comma_comm (.form ψ) (.form φ)) (.refl _))
          (.comma_assoc (.form φ) (.form ψ) (commaOfList L)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem iplContextEquiv_commaOfList {A : Type u} {Γ : PropContext (iplAlphabet A)}
    (hc : isCommaEquivBool Γ = true) :
    IPLContextEquiv Γ (commaOfList (iplContextFormulas Γ)) := by
  induction Γ with
  | form φ => exact .symm (.comma_empty_right (.form φ))
  | ctor c args ih =>
      cases c with
      | empty =>
          have : args = Fin.elim0 := funext fun i => Fin.elim0 i
          rw [this]; exact .refl iplEmpty
      | comma =>
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.comma args =
              iplComma (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.comma) (fin2_eq args)
          rw [heq] at hc ⊢
          simp only [isCommaEquivBool_comma, Bool.and_eq_true] at hc
          exact .trans (.comma_congr (ih _ hc.1) (ih _ hc.2))
            (iplContextEquiv_commaOfList_append _ _)
      | semi =>
          have heq : PropContext.ctor (P := iplAlphabet A) IPLCtor.semi args =
              iplSemi (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) :=
            congrArg (PropContext.ctor (P := iplAlphabet A) IPLCtor.semi) (fin2_eq args)
          rw [heq] at hc ⊢
          simp only [isCommaEquivBool_semi, Bool.and_eq_true, Bool.or_eq_true] at hc
          rcases hc with ⟨⟨hc₀, hc₁⟩, he₀ | he₁⟩
          · have hnil := List.isEmpty_iff.mp he₀
            simp only [iplContextFormulas_semi, hnil, List.nil_append]
            exact .trans (.semi_congr (iplContextEquiv_empty_of_nil hnil) (.refl _))
              (.trans (.semi_empty_left _) (ih _ hc₁))
          · have hnil := List.isEmpty_iff.mp he₁
            simp only [iplContextFormulas_semi, hnil, List.append_nil]
            exact .trans (.semi_congr (.refl _) (iplContextEquiv_empty_of_nil hnil))
              (.trans (.semi_empty_right _) (ih _ hc₀))

private def succedentToOpt {A : Type u} (Δ : PropContext (iplAlphabet A)) :
    Option (PropExpr (iplAlphabet A)) :=
  match iplContextFormulas Δ with | φ :: _ => some φ | [] => none

private def optToSuccedent {A : Type u} :
    Option (PropExpr (iplAlphabet A)) → PropContext (iplAlphabet A)
  | some φ => .form φ | none => iplEmpty

private theorem isLJSuccedent_optToSuccedent {A : Type u}
    (o : Option (PropExpr (iplAlphabet A))) : IsLJSuccedent (optToSuccedent o) := by
  cases o <;> simp [optToSuccedent]

private theorem optToSuccedent_succedentToOpt {A : Type u} {Δ : PropContext (iplAlphabet A)}
    (hΔ : IsLJSuccedent Δ) : optToSuccedent (succedentToOpt Δ) = Δ := by
  rcases hΔ with ⟨φ, rfl⟩ | rfl <;> rfl

private theorem succedentToOpt_eq_of_equiv {A : Type u} {Δ Δ' : PropContext (iplAlphabet A)}
    (hΔ : IsLJSuccedent Δ) (hΔ' : IsLJSuccedent Δ') (he : IPLContextEquiv Δ Δ') :
    succedentToOpt Δ = succedentToOpt Δ' := by
  have hp := (iplContextEquiv_perm_and_comma he).1
  rcases hΔ with ⟨φ, rfl⟩ | rfl <;> rcases hΔ' with ⟨ψ, rfl⟩ | rfl
  · simp only [iplContextFormulas_form, List.perm_singleton] at hp
    injection hp with hφ; subst hφ; rfl
  · have hl := hp.length_eq; simp at hl
  · have hl := hp.length_eq; simp at hl
  · rfl

private def PropExpr.iplSize {A : Type u} : PropExpr (iplAlphabet A) → ℕ
  | .atom _ => 1
  | .op .and a | .op .or a | .op .imp a =>
      1 + (a ⟨0, Nat.zero_lt_two⟩).iplSize + (a ⟨1, Nat.one_lt_two⟩).iplSize
  | .op .neg a => 1 + (a ⟨0, Nat.zero_lt_one⟩).iplSize

private inductive LJMultiD {A : Type u} :
    ℕ → Multiset (PropExpr (iplAlphabet A)) → Option (PropExpr (iplAlphabet A)) → Prop where
  | ax (φ) : LJMultiD 0 {φ} (some φ)
  | wL {d} (φ) {Γ o} : LJMultiD d Γ o → LJMultiD (d + 1) (φ ::ₘ Γ) o
  | wR {d} (φ) {Γ} : LJMultiD d Γ none → LJMultiD (d + 1) Γ (some φ)
  | cL {d} (φ) {Γ o} : LJMultiD d (φ ::ₘ φ ::ₘ Γ) o → LJMultiD (d + 1) (φ ::ₘ Γ) o
  | andR {d₁ d₂ Γ φ ψ} :
      LJMultiD d₁ Γ (some φ) → LJMultiD d₂ Γ (some ψ) → LJMultiD (d₁ + d₂ + 1) Γ (some (iplAnd φ ψ))
  | andL1 {d Γ o} (φ ψ) : LJMultiD d (φ ::ₘ Γ) o → LJMultiD (d + 1) (iplAnd φ ψ ::ₘ Γ) o
  | andL2 {d Γ o} (φ ψ) : LJMultiD d (ψ ::ₘ Γ) o → LJMultiD (d + 1) (iplAnd φ ψ ::ₘ Γ) o
  | negR {d Γ} (φ) : LJMultiD d (φ ::ₘ Γ) none → LJMultiD (d + 1) Γ (some (iplNeg φ))
  | orL {d₁ d₂ Γ o} (φ ψ) : LJMultiD d₁ (φ ::ₘ Γ) o → LJMultiD d₂ (ψ ::ₘ Γ) o →
      LJMultiD (d₁ + d₂ + 1) (iplOr φ ψ ::ₘ Γ) o
  | orR1 {d Γ} (φ ψ) : LJMultiD d Γ (some φ) → LJMultiD (d + 1) Γ (some (iplOr φ ψ))
  | orR2 {d Γ} (φ ψ) : LJMultiD d Γ (some ψ) → LJMultiD (d + 1) Γ (some (iplOr φ ψ))
  | negL {d Γ} (φ) : LJMultiD d Γ (some φ) → LJMultiD (d + 1) (iplNeg φ ::ₘ Γ) none
  | impR {d Γ} (φ ψ) : LJMultiD d (φ ::ₘ Γ) (some ψ) → LJMultiD (d + 1) Γ (some (iplImp φ ψ))
  | impL {d₁ d₂ Γ₁ Γ₂ o} (φ ψ) : LJMultiD d₁ Γ₁ (some φ) → LJMultiD d₂ (ψ ::ₘ Γ₂) o →
      LJMultiD (d₁ + d₂ + 1) (iplImp φ ψ ::ₘ (Γ₁ + Γ₂)) o

private def LJMulti {A : Type u} (Γ : Multiset (PropExpr (iplAlphabet A)))
    (o : Option (PropExpr (iplAlphabet A))) : Prop := ∃ d, LJMultiD d Γ o

private theorem LJMulti.weaken_opt {A : Type u} {Γ : Multiset (PropExpr (iplAlphabet A))}
    (h : LJMulti Γ none) (o : Option (PropExpr (iplAlphabet A))) : LJMulti Γ o := by
  rcases h with ⟨d, hd⟩; cases o with | none => exact ⟨d, hd⟩ | some φ => exact ⟨d + 1, .wR φ hd⟩

private theorem LJMulti.weaken_add {A : Type u}
    (Γ₁ : Multiset (PropExpr (iplAlphabet A))) {Γ₂ o} (h : LJMulti Γ₂ o) : LJMulti (Γ₁ + Γ₂) o := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa only [zero_add] using h
  | cons φ _ ih => rcases ih with ⟨d, hd⟩; simpa only [Multiset.cons_add] using ⟨d + 1, .wL φ hd⟩

private theorem LJMulti.contract_dup {A : Type u}
    (Γ₁ : Multiset (PropExpr (iplAlphabet A))) {Γ₂ o}
    (h : LJMulti (Γ₁ + (Γ₁ + Γ₂)) o) : LJMulti (Γ₁ + Γ₂) o := by
  induction Γ₁ using Multiset.induction_on generalizing Γ₂ with
  | empty => simpa only [zero_add] using h
  | cons φ Γ₁' ih =>
      have h' : LJMulti (Γ₁' + (Γ₁' + (φ ::ₘ φ ::ₘ Γ₂))) o := by
        have heq : Γ₁' + (Γ₁' + (φ ::ₘ φ ::ₘ Γ₂)) = (φ ::ₘ Γ₁') + ((φ ::ₘ Γ₁') + Γ₂) := by
          simp only [Multiset.cons_add, Multiset.add_cons]
        rwa [heq]
      rcases ih h' with ⟨d, hd⟩
      have hd' : LJMultiD d (φ ::ₘ φ ::ₘ (Γ₁' + Γ₂)) o := by
        simpa only [Multiset.add_cons] using hd
      simpa only [Multiset.cons_add] using ⟨d + 1, .cL φ hd'⟩

private theorem LJMulti.contract_replicate {A : Type u}
    {n : ℕ} {φ : PropExpr (iplAlphabet A)} {Γ o} (hn : 1 ≤ n)
    (h : LJMulti (Multiset.replicate n φ + Γ) o) : LJMulti (φ ::ₘ Γ) o := by
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simpa only [Nat.zero_add, Multiset.replicate_one, Multiset.singleton_add] using h
      | succ m =>
          rcases h with ⟨d, hd⟩
          have hd' : LJMultiD d (φ ::ₘ φ ::ₘ (Multiset.replicate m φ + Γ)) o := by
            simpa only [Multiset.replicate_succ, Multiset.cons_add] using hd
          exact ih (Nat.succ_pos m)
            (by simpa only [Multiset.replicate_succ, Multiset.cons_add] using ⟨d + 1, .cL φ hd'⟩)

private theorem decomp_cons_eq_replicate_add {α : Type*}
    {θ φ : α} {M' Γ₂ : Multiset α} {n : ℕ}
    (hM : θ ::ₘ M' = Multiset.replicate n φ + Γ₂) :
    (∃ k, n = k + 1 ∧ θ = φ ∧ M' = Multiset.replicate k φ + Γ₂) ∨
      (∃ Γ₂', Γ₂ = θ ::ₘ Γ₂' ∧ M' = Multiset.replicate n φ + Γ₂') := by
  have hmem : θ ∈ Multiset.replicate n φ + Γ₂ := hM ▸ Multiset.mem_cons_self θ M'
  rcases Multiset.mem_add.mp hmem with hrep | hΓ₂
  · rcases Multiset.mem_replicate.mp hrep with ⟨hn0, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact Or.inl ⟨k, rfl, rfl, (Multiset.cons_inj_right θ).mp
      (by simpa only [Multiset.replicate_succ, Multiset.cons_add] using hM)⟩
  · obtain ⟨Γ₂', rfl⟩ := Multiset.exists_cons_of_mem hΓ₂
    exact Or.inr ⟨Γ₂', rfl, (Multiset.cons_inj_right θ).mp
      (by simpa only [Multiset.add_cons] using hM)⟩

private theorem decomp_add_eq_replicate_add {α : Type*}
    {φ : α} {M₁ M₂ Γ₂ : Multiset α} {n : ℕ}
    (hM : M₁ + M₂ = Multiset.replicate n φ + Γ₂) :
    ∃ n₁ n₂ Γ₂a Γ₂b, M₁ = Multiset.replicate n₁ φ + Γ₂a ∧
      M₂ = Multiset.replicate n₂ φ + Γ₂b ∧ Γ₂ = Γ₂a + Γ₂b := by
  induction n generalizing M₁ M₂ Γ₂ with
  | zero =>
      simp only [Multiset.replicate_zero, zero_add] at hM
      exact ⟨0, 0, M₁, M₂, by simp, by simp, hM.symm⟩
  | succ k ih =>
      have hmem : φ ∈ M₁ + M₂ := by
        rw [hM, Multiset.replicate_succ, Multiset.cons_add]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hmem with hm₁ | hm₂
      · obtain ⟨M₁', rfl⟩ := Multiset.exists_cons_of_mem hm₁
        rcases ih ((Multiset.cons_inj_right φ).mp (by
            simpa only [Multiset.cons_add, Multiset.replicate_succ] using hM)) with
          ⟨n₁, n₂, Γ₂a, Γ₂b, rfl, rfl, rfl⟩
        exact ⟨n₁ + 1, n₂, Γ₂a, Γ₂b, by simp [Multiset.replicate_succ, Multiset.cons_add], rfl, rfl⟩
      · obtain ⟨M₂', rfl⟩ := Multiset.exists_cons_of_mem hm₂
        rcases ih ((Multiset.cons_inj_right φ).mp (by
            simpa only [Multiset.add_cons, Multiset.replicate_succ, Multiset.cons_add] using hM))
          with ⟨n₁, n₂, Γ₂a, Γ₂b, rfl, rfl, rfl⟩
        exact ⟨n₁, n₂ + 1, Γ₂a, Γ₂b, rfl, by simp [Multiset.replicate_succ, Multiset.cons_add], rfl⟩

private theorem ljMulti_multicut_aux {A : Type u} :
    ∀ sz : ℕ, ∀ (φ : PropExpr (iplAlphabet A)), φ.iplSize = sz →
      ∀ sd : ℕ, ∀ {d₁ d₂ n : ℕ} {Γ₁ Γ₂ : Multiset (PropExpr (iplAlphabet A))}
        {o : Option (PropExpr (iplAlphabet A))},
        d₁ + d₂ = sd → LJMultiD d₁ Γ₁ (some φ) →
        LJMultiD d₂ (Multiset.replicate n φ + Γ₂) o → LJMulti (Γ₁ + Γ₂) o := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih_sz =>
      intro φ hsz sd
      have cut_sub : ∀ {ψ : PropExpr (iplAlphabet A)}, ψ.iplSize < sz →
          ∀ {Δ₁ Δ₂ : Multiset (PropExpr (iplAlphabet A))} {o : Option (PropExpr (iplAlphabet A))},
            LJMulti Δ₁ (some ψ) → LJMulti (ψ ::ₘ Δ₂) o → LJMulti (Δ₁ + Δ₂) o := by
        intro ψ hlt Δ₁ Δ₂ o ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
        exact ih_sz ψ.iplSize hlt ψ rfl (e₁ + e₂) (n := 1) rfl he₁
          (by simpa only [Multiset.replicate_one, Multiset.singleton_add] using he₂)
      induction sd using Nat.strongRecOn with
      | ind sd ih_sd =>
          intro d₁ d₂ n Γ₁ Γ₂ o hsd h₁ h₂
          have cut_right :
              (∀ α β, φ = iplAnd α β → LJMulti Γ₁ (some α) ∧ LJMulti Γ₁ (some β)) →
              (∀ α β, φ = iplOr α β → LJMulti Γ₁ (some α) ∨ LJMulti Γ₁ (some β)) →
              (∀ α, φ = iplNeg α → LJMulti (α ::ₘ Γ₁) none) →
              (∀ α β, φ = iplImp α β → LJMulti (α ::ₘ Γ₁) (some β)) →
              LJMulti (Γ₁ + Γ₂) o := by
            intro h_and h_or h_neg h_imp
            cases n with
            | zero =>
                simp only [Multiset.replicate_zero, zero_add] at h₂
                exact LJMulti.weaken_add Γ₁ ⟨d₂, h₂⟩
            | succ k =>
                generalize hM : Multiset.replicate (k + 1) φ + Γ₂ = M at h₂
                cases h₂ with
                | ax χ =>
                    have hmem : φ ∈ ({χ} : Multiset _) := by
                      rw [← hM, Multiset.replicate_succ, Multiset.cons_add]
                      exact Multiset.mem_cons_self _ _
                    rw [Multiset.mem_singleton] at hmem; subst hmem
                    have hcard := congrArg Multiset.card hM
                    simp only [Multiset.card_add, Multiset.card_replicate,
                      Multiset.card_singleton] at hcard
                    have hΓ₂ : Γ₂ = 0 := Multiset.card_eq_zero.mp (by omega)
                    subst hΓ₂; simpa only [add_zero] using ⟨d₁, h₁⟩
                | @wL d₂' θ M' _ h₂' =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      exact ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂'
                    · rcases ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂' with ⟨e, he⟩
                      simpa only [Multiset.add_cons] using ⟨e + 1, .wL θ he⟩
                | @wR d₂' θ _ h₂' =>
                    subst hM
                    rcases ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂' with ⟨e, he⟩
                    exact ⟨e + 1, .wR θ he⟩
                | @cL d₂' θ M' _ h₂' =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      exact ih_sd (d₁ + d₂') (by omega) (n := k + 2) rfl h₁
                        (by simpa only [Multiset.replicate_succ, Multiset.cons_add] using h₂')
                    · rcases ih_sd (d₁ + d₂') (by omega) (n := k + 1) (Γ₂ := θ ::ₘ θ ::ₘ Γ₂')
                        rfl h₁ (by simpa only [Multiset.add_cons] using h₂') with ⟨e, he⟩
                      have he' : LJMultiD e (θ ::ₘ θ ::ₘ (Γ₁ + Γ₂')) o := by
                        simpa only [Multiset.add_cons] using he
                      simpa only [Multiset.add_cons] using ⟨e + 1, .cL θ he'⟩
                | @andR d₂a d₂b _ γ δ h₂a h₂b =>
                    subst hM
                    rcases ih_sd (d₁ + d₂a) (by omega) rfl h₁ h₂a with ⟨ea, hea⟩
                    rcases ih_sd (d₁ + d₂b) (by omega) rfl h₁ h₂b with ⟨eb, heb⟩
                    exact ⟨ea + eb + 1, .andR hea heb⟩
                | @andL1 d₂' M' _ γ δ h₂' =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', heq, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      have hsz_g : γ.iplSize < sz := by
                        rw [← hsz, ← heq]; change γ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                      have hsub : LJMulti (γ ::ₘ (Γ₁ + Γ₂)) o := by
                        simpa only [Multiset.add_cons] using
                          ih_sd (d₁ + d₂') (by omega) (n := k) (Γ₂ := γ ::ₘ Γ₂) rfl h₁
                            (by simpa only [Multiset.add_cons] using h₂')
                      exact LJMulti.contract_dup Γ₁ (cut_sub hsz_g (h_and γ δ heq.symm).1 hsub)
                    · rcases ih_sd (d₁ + d₂') (by omega) (n := k + 1) (Γ₂ := γ ::ₘ Γ₂') rfl h₁
                        (by simpa only [Multiset.add_cons] using h₂') with ⟨e, he⟩
                      simpa only [Multiset.add_cons] using
                        ⟨e + 1, .andL1 γ δ (by simpa only [Multiset.add_cons] using he)⟩
                | @andL2 d₂' M' _ γ δ h₂' =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', heq, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      have hsz_d : δ.iplSize < sz := by
                        rw [← hsz, ← heq]; change δ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                      have hsub : LJMulti (δ ::ₘ (Γ₁ + Γ₂)) o := by
                        simpa only [Multiset.add_cons] using
                          ih_sd (d₁ + d₂') (by omega) (n := k) (Γ₂ := δ ::ₘ Γ₂) rfl h₁
                            (by simpa only [Multiset.add_cons] using h₂')
                      exact LJMulti.contract_dup Γ₁ (cut_sub hsz_d (h_and γ δ heq.symm).2 hsub)
                    · rcases ih_sd (d₁ + d₂') (by omega) (n := k + 1) (Γ₂ := δ ::ₘ Γ₂') rfl h₁
                        (by simpa only [Multiset.add_cons] using h₂') with ⟨e, he⟩
                      simpa only [Multiset.add_cons] using
                        ⟨e + 1, .andL2 γ δ (by simpa only [Multiset.add_cons] using he)⟩
                | @negR d₂' _ γ h₂' =>
                    subst hM
                    rcases ih_sd (d₁ + d₂') (by omega) (n := k + 1) (Γ₂ := γ ::ₘ Γ₂) rfl h₁
                      (by simpa only [Multiset.add_cons] using h₂') with ⟨e, he⟩
                    exact ⟨e + 1, .negR γ (by simpa only [Multiset.add_cons] using he)⟩
                | @orL d₂a d₂b M' _ γ δ h₂a h₂b =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', heq, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      rcases h_or γ δ heq.symm with hγ | hδ
                      · have hsz_g : γ.iplSize < sz := by
                          rw [← hsz, ← heq]; change γ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                        have hsub : LJMulti (γ ::ₘ (Γ₁ + Γ₂)) o := by
                          simpa only [Multiset.add_cons] using
                            ih_sd (d₁ + d₂a) (by omega) (n := k) (Γ₂ := γ ::ₘ Γ₂) rfl h₁
                              (by simpa only [Multiset.add_cons] using h₂a)
                        exact LJMulti.contract_dup Γ₁ (cut_sub hsz_g hγ hsub)
                      · have hsz_d : δ.iplSize < sz := by
                          rw [← hsz, ← heq]; change δ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                        have hsub : LJMulti (δ ::ₘ (Γ₁ + Γ₂)) o := by
                          simpa only [Multiset.add_cons] using
                            ih_sd (d₁ + d₂b) (by omega) (n := k) (Γ₂ := δ ::ₘ Γ₂) rfl h₁
                              (by simpa only [Multiset.add_cons] using h₂b)
                        exact LJMulti.contract_dup Γ₁ (cut_sub hsz_d hδ hsub)
                    · rcases ih_sd (d₁ + d₂a) (by omega) (n := k + 1) (Γ₂ := γ ::ₘ Γ₂') rfl h₁
                        (by simpa only [Multiset.add_cons] using h₂a) with ⟨ea, hea⟩
                      rcases ih_sd (d₁ + d₂b) (by omega) (n := k + 1) (Γ₂ := δ ::ₘ Γ₂') rfl h₁
                        (by simpa only [Multiset.add_cons] using h₂b) with ⟨eb, heb⟩
                      simpa only [Multiset.add_cons] using ⟨ea + eb + 1,
                        .orL γ δ (by simpa only [Multiset.add_cons] using hea)
                          (by simpa only [Multiset.add_cons] using heb)⟩
                | @orR1 d₂' _ γ δ h₂' =>
                    subst hM
                    rcases ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂' with ⟨e, he⟩
                    exact ⟨e + 1, .orR1 γ δ he⟩
                | @orR2 d₂' _ γ δ h₂' =>
                    subst hM
                    rcases ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂' with ⟨e, he⟩
                    exact ⟨e + 1, .orR2 γ δ he⟩
                | @negL d₂' M' γ h₂' =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', heq, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
                    · injection hk' with hk_eq; subst hk_eq
                      have hsz_g : γ.iplSize < sz := by
                        rw [← hsz, ← heq]; change γ.iplSize < 1 + γ.iplSize; omega
                      have hcut := cut_sub hsz_g (ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂')
                        (h_neg γ heq.symm)
                      have hperm : Γ₁ + Γ₂ + Γ₁ = Γ₁ + (Γ₁ + Γ₂) := by ac_rfl
                      exact LJMulti.contract_dup Γ₁ (hperm ▸ hcut)
                    · rcases ih_sd (d₁ + d₂') (by omega) rfl h₁ h₂' with ⟨e, he⟩
                      simpa only [Multiset.add_cons] using ⟨e + 1, .negL γ he⟩
                | @impR d₂' _ γ δ h₂' =>
                    subst hM
                    rcases ih_sd (d₁ + d₂') (by omega) (n := k + 1) (Γ₂ := γ ::ₘ Γ₂) rfl h₁
                      (by simpa only [Multiset.add_cons] using h₂') with ⟨e, he⟩
                    exact ⟨e + 1, .impR γ δ (by simpa only [Multiset.add_cons] using he)⟩
                | @impL d₂a d₂b Δ₁ Δ₂ _ γ δ h₂a h₂b =>
                    rcases decomp_cons_eq_replicate_add hM.symm with
                      ⟨k', hk', heq, hΔ⟩ | ⟨Γ₂', rfl, hΔ⟩
                    · injection hk' with hk_eq; subst hk_eq
                      have hsz_g : γ.iplSize < sz := by
                        rw [← hsz, ← heq]; change γ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                      have hsz_d : δ.iplSize < sz := by
                        rw [← hsz, ← heq]; change δ.iplSize < 1 + γ.iplSize + δ.iplSize; omega
                      rcases decomp_add_eq_replicate_add hΔ with
                        ⟨n₁, n₂, Γ₂a, Γ₂b, rfl, rfl, rfl⟩
                      have hsub_a := ih_sd (d₁ + d₂a) (by omega) rfl h₁ h₂a
                      have hsub_b : LJMulti (δ ::ₘ (Γ₁ + Γ₂b)) o := by
                        simpa only [Multiset.add_cons] using
                          ih_sd (d₁ + d₂b) (by omega) (n := n₂) (Γ₂ := δ ::ₘ Γ₂b) rfl h₁
                            (by simpa only [Multiset.add_cons] using h₂b)
                      have hp₁ : Γ₁ + Γ₂a + Γ₁ = Γ₁ + (Γ₁ + Γ₂a) := by ac_rfl
                      have hδ := LJMulti.contract_dup Γ₁
                        (hp₁ ▸ cut_sub hsz_g hsub_a (h_imp γ δ heq.symm))
                      have hp₂ : Γ₁ + Γ₂a + (Γ₁ + Γ₂b) = Γ₁ + (Γ₁ + (Γ₂a + Γ₂b)) := by ac_rfl
                      exact LJMulti.contract_dup Γ₁ (hp₂ ▸ cut_sub hsz_d hδ hsub_b)
                    · rcases decomp_add_eq_replicate_add hΔ with
                        ⟨n₁, n₂, Γ₂a, Γ₂b, rfl, rfl, rfl⟩
                      rcases ih_sd (d₁ + d₂a) (by omega) rfl h₁ h₂a with ⟨ea, hea⟩
                      rcases ih_sd (d₁ + d₂b) (by omega) (n := n₂) (Γ₂ := δ ::ₘ Γ₂b) rfl h₁
                        (by simpa only [Multiset.add_cons] using h₂b) with ⟨eb, heb⟩
                      have hstep : LJMulti (iplImp γ δ ::ₘ ((Γ₁ + Γ₂a) + (Γ₁ + Γ₂b))) o :=
                        ⟨ea + eb + 1, .impL γ δ hea (by simpa only [Multiset.add_cons] using heb)⟩
                      have hp : iplImp γ δ ::ₘ ((Γ₁ + Γ₂a) + (Γ₁ + Γ₂b)) =
                          Γ₁ + (Γ₁ + (iplImp γ δ ::ₘ (Γ₂a + Γ₂b))) := by
                        simp only [Multiset.add_cons]; ac_rfl
                      exact LJMulti.contract_dup Γ₁ (hp ▸ hstep)
          cases n with
          | zero =>
              simp only [Multiset.replicate_zero, zero_add] at h₂
              exact LJMulti.weaken_add Γ₁ ⟨d₂, h₂⟩
          | succ k =>
              generalize hφ_opt : (some φ : Option (PropExpr (iplAlphabet A))) = o₁ at h₁
              cases h₁ with
              | ax ψ =>
                  injection hφ_opt with hψ; subst hψ
                  simpa only [Multiset.singleton_add] using
                    LJMulti.contract_replicate (Nat.succ_pos k) ⟨d₂, h₂⟩
              | @wL d₁' ψ Γ₁' _ h₁' =>
                  subst hφ_opt
                  rcases ih_sd (d₁' + d₂) (by omega) rfl h₁' h₂ with ⟨e, he⟩
                  simpa only [Multiset.cons_add] using ⟨e + 1, .wL ψ he⟩
              | @wR d₁' _ _ h₁' =>
                  exact LJMulti.weaken_opt
                    (by rw [add_comm]; exact LJMulti.weaken_add Γ₂ ⟨d₁', h₁'⟩) o
              | @cL d₁' ψ Γ₁' _ h₁' =>
                  subst hφ_opt
                  rcases ih_sd (d₁' + d₂) (by omega) rfl h₁' h₂ with ⟨e, he⟩
                  simpa only [Multiset.cons_add] using
                    ⟨e + 1, .cL ψ (by simpa only [Multiset.cons_add] using he)⟩
              | @andL1 d₁' Γ₁' _ α β h₁' =>
                  subst hφ_opt
                  rcases ih_sd (d₁' + d₂) (by omega) rfl h₁' h₂ with ⟨e, he⟩
                  simpa only [Multiset.cons_add] using
                    ⟨e + 1, .andL1 α β (by simpa only [Multiset.cons_add] using he)⟩
              | @andL2 d₁' Γ₁' _ α β h₁' =>
                  subst hφ_opt
                  rcases ih_sd (d₁' + d₂) (by omega) rfl h₁' h₂ with ⟨e, he⟩
                  simpa only [Multiset.cons_add] using
                    ⟨e + 1, .andL2 α β (by simpa only [Multiset.cons_add] using he)⟩
              | @orL d₁a d₁b Γ₁' _ α β h₁a h₁b =>
                  subst hφ_opt
                  rcases ih_sd (d₁a + d₂) (by omega) rfl h₁a h₂ with ⟨ea, hea⟩
                  rcases ih_sd (d₁b + d₂) (by omega) rfl h₁b h₂ with ⟨eb, heb⟩
                  simpa only [Multiset.cons_add] using ⟨ea + eb + 1,
                    .orL α β (by simpa only [Multiset.cons_add] using hea)
                      (by simpa only [Multiset.cons_add] using heb)⟩
              | negL => cases hφ_opt
              | @impL d₁a d₁b Δ₁ Δ₂ _ α β h₁a h₁b =>
                  subst hφ_opt
                  rcases ih_sd (d₁b + d₂) (by omega) rfl h₁b h₂ with ⟨eb, heb⟩
                  have hstep : LJMulti (iplImp α β ::ₘ (Δ₁ + (Δ₂ + Γ₂))) o :=
                    ⟨d₁a + eb + 1, .impL α β h₁a (by simpa only [Multiset.cons_add] using heb)⟩
                  have hp : iplImp α β ::ₘ (Δ₁ + (Δ₂ + Γ₂)) =
                      iplImp α β ::ₘ (Δ₁ + Δ₂) + Γ₂ := by
                    simp only [Multiset.cons_add, add_assoc]
                  exact hp ▸ hstep
              | @andR _ _ _ _ _ h₁a h₁b =>
                  injection hφ_opt with hφ_eq; subst hφ_eq
                  exact cut_right
                    (fun _ _ h => by
                      rcases iplAnd_inj.mp h with ⟨rfl, rfl⟩; exact ⟨⟨_, h₁a⟩, ⟨_, h₁b⟩⟩)
                    (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
              | @negR _ _ _ h₁a =>
                  injection hφ_opt with hφ_eq; subst hφ_eq
                  exact cut_right (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    (fun _ heq => by rcases iplNeg_inj.mp heq with rfl; exact ⟨_, h₁a⟩)
                    (fun _ _ h => by cases h)
              | @orR1 _ _ _ _ h₁a =>
                  injection hφ_opt with hφ_eq; subst hφ_eq
                  exact cut_right (fun _ _ h => by cases h)
                    (fun _ _ h => by rcases iplOr_inj.mp h with ⟨rfl, rfl⟩; exact Or.inl ⟨_, h₁a⟩)
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
              | @orR2 _ _ _ _ h₁a =>
                  injection hφ_opt with hφ_eq; subst hφ_eq
                  exact cut_right (fun _ _ h => by cases h)
                    (fun _ _ h => by rcases iplOr_inj.mp h with ⟨rfl, rfl⟩; exact Or.inr ⟨_, h₁a⟩)
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
              | @impR _ _ _ _ h₁a =>
                  injection hφ_opt with hφ_eq; subst hφ_eq
                  exact cut_right (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    (fun _ h => by cases h)
                    (fun _ _ heq => by rcases iplImp_inj.mp heq with ⟨rfl, rfl⟩; exact ⟨_, h₁a⟩)

private theorem ljProves_to_ljMulti {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ Δ) :
    LJMulti (Multiset.ofList (iplContextFormulas Γ)) (succedentToOpt Δ) := by
  induction h with
  | ax φ => exact ⟨0, .ax φ⟩
  | wL φ _ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .wL φ hd⟩
  | wR φ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .wR φ hd⟩
  | cL φ _ _ ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨d + 1, .cL φ (by simpa only [iplContextFormulas_comma, iplContextFormulas_form,
        List.singleton_append, ← Multiset.cons_coe] using hd)⟩
  | exch hΔ hΓ hΔe h' ih =>
      have hp : Multiset.ofList (iplContextFormulas _) = Multiset.ofList (iplContextFormulas _) :=
        Multiset.coe_eq_coe.mpr (iplContextEquiv_perm_and_comma hΓ).1
      rwa [hp, succedentToOpt_eq_of_equiv hΔ h'.isLJSuccedent hΔe]
  | andR _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁⟩; rcases ih₂ with ⟨d₂, hd₂⟩; exact ⟨d₁ + d₂ + 1, .andR hd₁ hd₂⟩
  | andL1 φ ψ _ _ ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨d + 1, .andL1 φ ψ (by simpa only [iplContextFormulas_comma, iplContextFormulas_form,
        List.singleton_append, ← Multiset.cons_coe] using hd)⟩
  | andL2 φ ψ _ _ ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨d + 1, .andL2 φ ψ (by simpa only [iplContextFormulas_comma, iplContextFormulas_form,
        List.singleton_append, ← Multiset.cons_coe] using hd)⟩
  | negR φ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .negR φ hd⟩
  | orL φ ψ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁⟩; rcases ih₂ with ⟨d₂, hd₂⟩
      exact ⟨d₁ + d₂ + 1, .orL φ ψ
        (by simpa only [iplContextFormulas_comma, iplContextFormulas_form, List.singleton_append,
          ← Multiset.cons_coe] using hd₁)
        (by simpa only [iplContextFormulas_comma, iplContextFormulas_form, List.singleton_append,
          ← Multiset.cons_coe] using hd₂)⟩
  | orR1 φ ψ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .orR1 φ ψ hd⟩
  | orR2 φ ψ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .orR2 φ ψ hd⟩
  | negL φ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .negL φ hd⟩
  | impR φ ψ _ ih => rcases ih with ⟨d, hd⟩; exact ⟨d + 1, .impR φ ψ hd⟩
  | @impL Γ₁ Γ₂ Δ₀ φ ψ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, hd₁⟩; rcases ih₂ with ⟨d₂, hd₂⟩
      have hd₂' :
          LJMultiD d₂ (ψ ::ₘ Multiset.ofList (iplContextFormulas Γ₂)) (succedentToOpt Δ₀) := by
        simpa only [iplContextFormulas_comma, iplContextFormulas_form, List.singleton_append,
          ← Multiset.cons_coe] using hd₂
      simpa only [iplContextFormulas_comma, iplContextFormulas_form, List.singleton_append,
        Multiset.coe_add, ← Multiset.cons_coe] using ⟨d₁ + d₂ + 1, .impL φ ψ hd₁ hd₂'⟩

private theorem ljMultiD_to_ljProves {A : Type u} {d : ℕ}
    {M : Multiset (PropExpr (iplAlphabet A))} {o : Option (PropExpr (iplAlphabet A))}
    (h : LJMultiD d M o) :
    ∀ L : List (PropExpr (iplAlphabet A)), Multiset.ofList L = M →
      LJProves (commaOfList L) (optToSuccedent o) := by
  induction h with
  | ax φ =>
      intro L hL
      exact .exch (isLJSuccedent_form φ)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL))
        (.refl _) (.exch (isLJSuccedent_form φ) (.comma_empty_right (.form φ)) (.refl _) (.ax φ))
  | @wL _ φ Γ o₀ _ ih =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.wL φ (isLJSuccedent_optToSuccedent o₀) (ih L' rfl))
  | wR φ _ ih => intro L hL; exact .wR φ (ih L hL)
  | @cL _ φ Γ o₀ _ ih =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.cL φ (isLJSuccedent_optToSuccedent o₀) (ih (φ :: φ :: L') rfl))
  | andR _ _ ih₁ ih₂ => intro L hL; exact .andR (ih₁ L hL) (ih₂ L hL)
  | @andL1 _ Γ o₀ φ ψ _ ih =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.andL1 φ ψ (isLJSuccedent_optToSuccedent o₀) (ih (φ :: L') rfl))
  | @andL2 _ Γ o₀ φ ψ _ ih =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.andL2 φ ψ (isLJSuccedent_optToSuccedent o₀) (ih (ψ :: L') rfl))
  | negR φ _ ih => intro L hL; exact .negR φ (ih (φ :: L) (congrArg (φ ::ₘ ·) hL))
  | @orL _ _ Γ o₀ φ ψ _ _ ih₁ ih₂ =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.orL φ ψ (isLJSuccedent_optToSuccedent o₀) (ih₁ (φ :: L') rfl) (ih₂ (ψ :: L') rfl))
  | orR1 φ ψ _ ih => intro L hL; exact .orR1 φ ψ (ih L hL)
  | orR2 φ ψ _ ih => intro L hL; exact .orR2 φ ψ (ih L hL)
  | @negL _ Γ φ _ ih =>
      intro L hL; obtain ⟨L', rfl⟩ := Quotient.exists_rep Γ
      exact .exch isLJSuccedent_empty
        (iplContextEquiv_commaOfList_perm (Multiset.coe_eq_coe.mp hL)) (.refl _)
        (.negL φ (ih L' rfl))
  | impR φ ψ _ ih => intro L hL; exact .impR φ ψ (ih (φ :: L) (congrArg (φ ::ₘ ·) hL))
  | @impL _ _ Γ₁ Γ₂ o₀ φ ψ _ _ ih₁ ih₂ =>
      intro L hL
      obtain ⟨L₁, rfl⟩ := Quotient.exists_rep Γ₁
      obtain ⟨L₂, rfl⟩ := Quotient.exists_rep Γ₂
      have hL' : Multiset.ofList L = Multiset.ofList (iplImp φ ψ :: (L₁ ++ L₂)) := by
        change Multiset.ofList L = iplImp φ ψ ::ₘ (Multiset.ofList L₁ + Multiset.ofList L₂) at hL
        simpa only [Multiset.coe_add, ← Multiset.cons_coe] using hL
      have hp : L.Perm (iplImp φ ψ :: (L₁ ++ L₂)) := Multiset.coe_eq_coe.mp hL'
      exact .exch (isLJSuccedent_optToSuccedent o₀)
        (.trans (iplContextEquiv_commaOfList_perm hp)
          (.comma_congr (.refl _) (.symm (iplContextEquiv_commaOfList_append L₁ L₂))))
        (.refl _) (.impL φ ψ (isLJSuccedent_optToSuccedent o₀) (ih₁ L₁ rfl) (ih₂ (ψ :: L₂) rfl))

/-- Syntactic cut admissibility for `LJ`: from `Γ₁ ▷ φ` and `φ , Γ₂ ▷ Δ`, one derives
`Γ₁ , Γ₂ ▷ Δ` in `LJ`. -/
theorem LJProves.cut {A : Type u} {Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)}
    {φ : PropExpr (iplAlphabet A)}
    (h₁ : LJProves Γ₁ (.form φ)) (h₂ : LJProves (iplComma (.form φ) Γ₂) Δ) :
    LJProves (iplComma Γ₁ Γ₂) Δ := by
  have hc₁ : isCommaEquivBool Γ₁ = true := ljProves_isCommaEquivBool h₁
  have hc₂ : isCommaEquivBool Γ₂ = true := by
    have h := ljProves_isCommaEquivBool h₂
    rw [isCommaEquivBool_comma] at h
    exact (Bool.true_and _).symm.trans h
  have hΔ : IsLJSuccedent Δ := h₂.isLJSuccedent
  rcases ljProves_to_ljMulti h₁ with ⟨d₁, hd₁⟩
  rcases ljProves_to_ljMulti h₂ with ⟨d₂, hd₂⟩
  have hd₂' : LJMultiD d₂
      (Multiset.replicate 1 φ + Multiset.ofList (iplContextFormulas Γ₂)) (succedentToOpt Δ) := by
    simpa only [Multiset.replicate_one, Multiset.singleton_add, iplContextFormulas_comma,
      iplContextFormulas_form, List.singleton_append, ← Multiset.cons_coe] using hd₂
  rcases ljMulti_multicut_aux φ.iplSize φ rfl (d₁ + d₂) rfl hd₁ hd₂' with ⟨d, hd⟩
  have hnorm : LJProves (commaOfList (iplContextFormulas Γ₁ ++ iplContextFormulas Γ₂))
      (optToSuccedent (succedentToOpt Δ)) :=
    ljMultiD_to_ljProves hd (iplContextFormulas Γ₁ ++ iplContextFormulas Γ₂)
      (by simp only [Multiset.coe_add])
  rw [optToSuccedent_succedentToOpt hΔ] at hnorm
  exact .exch hΔ
    (.trans (.comma_congr (iplContextEquiv_commaOfList hc₁) (iplContextEquiv_commaOfList hc₂))
      (iplContextEquiv_commaOfList_append _ _)) (.refl _) hnorm

/-- Context-level left weakening in `LJ` for any comma-built context `Γ₁`. -/
theorem LJProves.weaken_left {A : Type u} {Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)}
    (h₁ : IsCommaContext Γ₁) (h : LJProves Γ₂ Δ) : LJProves (iplComma Γ₁ Γ₂) Δ := by
  have hΔ : IsLJSuccedent Δ := h.isLJSuccedent
  induction h₁ generalizing Γ₂ with
  | form φ => exact .wL φ hΔ h
  | empty => exact .exch hΔ (.comma_empty_left Γ₂) (.refl _) h
  | comma _ _ ih₁ ih₂ =>
      exact .exch hΔ (.comma_assoc _ _ Γ₂) (.refl _) (ih₁ (ih₂ h))

/-- Context-level self-contraction in `LJ`: from `Γ , Γ ▷ Δ` one derives `Γ ▷ Δ`. -/
theorem LJProves.contract_self {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves (iplComma Γ Γ) Δ) : LJProves Γ Δ := by
  have hc : isCommaEquivBool Γ = true := by
    have h' := ljProves_isCommaEquivBool h
    rw [isCommaEquivBool_comma, Bool.and_eq_true] at h'
    exact h'.1
  have hΔ : IsLJSuccedent Δ := h.isLJSuccedent
  have hm : LJMulti (Multiset.ofList (iplContextFormulas Γ) +
      (Multiset.ofList (iplContextFormulas Γ) + 0)) (succedentToOpt Δ) := by
    simpa only [add_zero, iplContextFormulas_comma, Multiset.coe_add] using ljProves_to_ljMulti h
  rcases LJMulti.contract_dup (Multiset.ofList (iplContextFormulas Γ)) hm with ⟨d, hd⟩
  have hd' : LJMultiD d (Multiset.ofList (iplContextFormulas Γ)) (succedentToOpt Δ) := by
    simpa only [add_zero] using hd
  have hnorm : LJProves (commaOfList (iplContextFormulas Γ)) (optToSuccedent (succedentToOpt Δ)) :=
    ljMultiD_to_ljProves hd' (iplContextFormulas Γ) rfl
  rw [optToSuccedent_succedentToOpt hΔ] at hnorm
  exact .exch hΔ (iplContextEquiv_commaOfList hc) (.refl _) hnorm

/-- Generalized cut-with-contraction in `LJ`: from `Γ ▷ φ` and `φ , Γ ▷ Δ`, one derives `Γ ▷ Δ`. -/
theorem LJProves.cut_same {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    {φ : PropExpr (iplAlphabet A)}
    (h₁ : LJProves Γ (.form φ)) (h₂ : LJProves (iplComma (.form φ) Γ) Δ) :
    LJProves Γ Δ :=
  (h₁.cut h₂).contract_self

private theorem commaOfList_isCommaContext {A : Type u}
    (L : List (PropExpr (iplAlphabet A))) : IsCommaContext (commaOfList L) := by
  induction L with
  | nil => exact .empty
  | cons φ _ ih => exact .comma (.form φ) ih

/-- Every `LJ`-provable sequent has an antecedent coherently equivalent to a comma-built context. -/
theorem LJProves.exists_isCommaContext_equiv {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : LJProves Γ Δ) :
    ∃ Γ' : PropContext (iplAlphabet A), IsCommaContext Γ' ∧ IPLContextEquiv Γ Γ' :=
  ⟨commaOfList (iplContextFormulas Γ), commaOfList_isCommaContext _,
    iplContextEquiv_commaOfList (ljProves_isCommaEquivBool h)⟩

/-- Left weakening by any antecedent `Γ₂` that occurs in some `LJ`-provable sequent. -/
theorem LJProves.weaken_of_provable {A : Type u} {Γ₁ Γ₂ Δ₁ Δ₂ : PropContext (iplAlphabet A)}
    (h₁ : LJProves Γ₁ Δ₁) (h₂ : LJProves Γ₂ Δ₂) : LJProves (iplComma Γ₁ Γ₂) Δ₁ := by
  rcases h₂.exists_isCommaContext_equiv with ⟨Γ₂', hc₂, he₂⟩
  exact .exch h₁.isLJSuccedent
    (.trans (.comma_comm Γ₁ Γ₂) (.comma_congr he₂ (.refl _))) (.refl _) (h₁.weaken_left hc₂)

/-- `IPLContextEquiv` preserves the multiset (permutation) of formulas occurring in a context. -/
theorem IPLContextEquiv.formulas_perm {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (h : IPLContextEquiv Γ Δ) : (iplContextFormulas Γ).Perm (iplContextFormulas Δ) :=
  (iplContextEquiv_perm_and_comma h).1

/-- Any two comma-built contexts with permuting formula lists are coherently equivalent. -/
theorem IsCommaContext.equiv_of_perm {A : Type u} {Γ Δ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) (hΔ : IsCommaContext Δ)
    (hp : (iplContextFormulas Γ).Perm (iplContextFormulas Δ)) : IPLContextEquiv Γ Δ := by
  have hb : ∀ Θ : PropContext (iplAlphabet A), IsCommaContext Θ → isCommaEquivBool Θ = true := by
    intro Θ hΘ
    induction hΘ with
    | form | empty => rfl
    | comma _ _ ih₁ ih₂ => rw [isCommaEquivBool_comma, ih₁, ih₂]; rfl
  exact .trans (iplContextEquiv_commaOfList (hb Γ hΓ))
    (.trans (iplContextEquiv_commaOfList_perm hp) (.symm (iplContextEquiv_commaOfList (hb Δ hΔ))))

private def semiOfList {A : Type u} :
    List (PropExpr (iplAlphabet A)) → PropContext (iplAlphabet A)
  | [] => iplEmpty
  | φ :: L => iplSemi (.form φ) (semiOfList L)

private theorem iplContextEquiv_semiOfList_append {A : Type u}
    (L₁ L₂ : List (PropExpr (iplAlphabet A))) :
    IPLContextEquiv (iplSemi (semiOfList L₁) (semiOfList L₂)) (semiOfList (L₁ ++ L₂)) := by
  induction L₁ with
  | nil => exact .semi_empty_left _
  | cons φ _ ih => exact .trans (.semi_assoc (.form φ) _ _) (.semi_congr (.refl _) ih)

private theorem iplContextEquiv_semiOfList_perm {A : Type u}
    {L₁ L₂ : List (PropExpr (iplAlphabet A))} (hp : L₁.Perm L₂) :
    IPLContextEquiv (semiOfList L₁) (semiOfList L₂) := by
  induction hp with
  | nil => exact .refl _
  | cons _ _ ih => exact .semi_congr (.refl _) ih
  | swap φ ψ L =>
      exact .trans (.symm (.semi_assoc (.form ψ) (.form φ) (semiOfList L)))
        (.trans (.semi_congr (.semi_comm (.form ψ) (.form φ)) (.refl _))
          (.semi_assoc (.form φ) (.form ψ) (semiOfList L)))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

private theorem isSemiContext_equiv_semiOfList {A : Type u} {Δ : PropContext (iplAlphabet A)}
    (hΔ : IsSemiContext Δ) : IPLContextEquiv Δ (semiOfList (iplContextFormulas Δ)) := by
  induction hΔ with
  | form φ => exact .symm (.semi_empty_right (.form φ))
  | empty => exact .refl iplEmpty
  | semi _ _ ih₁ ih₂ =>
      exact .trans (.semi_congr ih₁ ih₂) (iplContextEquiv_semiOfList_append _ _)

/-- Any two semicolon-built contexts with permuting formula lists are coherently equivalent. -/
theorem IsSemiContext.equiv_of_perm {A : Type u} {Δ₁ Δ₂ : PropContext (iplAlphabet A)}
    (h₁ : IsSemiContext Δ₁) (h₂ : IsSemiContext Δ₂)
    (hp : (iplContextFormulas Δ₁).Perm (iplContextFormulas Δ₂)) : IPLContextEquiv Δ₁ Δ₂ :=
  .trans (isSemiContext_equiv_semiOfList h₁)
    (.trans (iplContextEquiv_semiOfList_perm hp) (.symm (isSemiContext_equiv_semiOfList h₂)))

/-- Every context with no formulas is coherently equivalent to `∅`. -/
theorem IPLContextEquiv.of_formulas_nil {A : Type u} {Γ : PropContext (iplAlphabet A)}
    (h : iplContextFormulas Γ = []) : IPLContextEquiv Γ iplEmpty :=
  iplContextEquiv_empty_of_nil h

private theorem exists_perm_cons_of_mem {α : Type*} {x : α} {L : List α} (h : x ∈ L) :
    ∃ L', L.Perm (x :: L') := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨ys, .refl _⟩
      · rcases ih h' with ⟨L', hp⟩
        exact ⟨y :: L', (hp.cons y).trans (.swap x y L')⟩

/-- A comma-context is equivalent to `comma` of a formula and another comma-context whenever that
formula occurs in its formula list. -/
theorem IsCommaContext.equiv_comma_of_mem {A : Type u} {Γ : PropContext (iplAlphabet A)}
    (hΓ : IsCommaContext Γ) {φ : PropExpr (iplAlphabet A)} (hm : φ ∈ iplContextFormulas Γ) :
    ∃ Γ', IsCommaContext Γ' ∧ IPLContextEquiv Γ (iplComma (.form φ) Γ') := by
  obtain ⟨L', hp⟩ := exists_perm_cons_of_mem hm
  refine ⟨commaOfList L', commaOfList_isCommaContext L', ?_⟩
  have heq : iplContextFormulas (iplComma (.form φ) (commaOfList L')) = φ :: L' := by
    have hf : ∀ L : List (PropExpr (iplAlphabet A)), iplContextFormulas (commaOfList L) = L := by
      intro L; induction L with | nil => rfl | cons ψ _ ih => simp [commaOfList, ih]
    simp [hf]
  exact hΓ.equiv_of_perm (.comma (.form φ) (commaOfList_isCommaContext L'))
    (heq.symm ▸ hp)

/-- If `Γ₁ , Γ₂` is coherently equivalent to a comma-built context, then so are `Γ₁` and `Γ₂`. -/
theorem IPLContextEquiv.comma_components_equiv_isCommaContext {A : Type u}
    {Γ₁ Γ₂ Γc : PropContext (iplAlphabet A)}
    (hΓc : IsCommaContext Γc) (heq : IPLContextEquiv (iplComma Γ₁ Γ₂) Γc) :
    (∃ Γ₁', IsCommaContext Γ₁' ∧ IPLContextEquiv Γ₁ Γ₁') ∧
      (∃ Γ₂', IsCommaContext Γ₂' ∧ IPLContextEquiv Γ₂ Γ₂') := by
  have hb : ∀ Θ : PropContext (iplAlphabet A), IsCommaContext Θ → isCommaEquivBool Θ = true := by
    intro Θ hΘ
    induction hΘ with
    | form | empty => rfl
    | comma _ _ ih₁ ih₂ => rw [isCommaEquivBool_comma, ih₁, ih₂]; rfl
  have h12 : isCommaEquivBool (iplComma Γ₁ Γ₂) = true :=
    (iplContextEquiv_perm_and_comma heq).2.trans (hb Γc hΓc)
  rw [isCommaEquivBool_comma, Bool.and_eq_true] at h12
  exact ⟨⟨commaOfList (iplContextFormulas Γ₁), commaOfList_isCommaContext _,
      iplContextEquiv_commaOfList h12.1⟩,
    ⟨commaOfList (iplContextFormulas Γ₂), commaOfList_isCommaContext _,
      iplContextEquiv_commaOfList h12.2⟩⟩

/-- Left weakening in `LJ` by any context coherently equivalent to a comma-built context. -/
theorem LJProves.weaken_left_of_equiv_comma {A : Type u} {Γ₁ Γ₂ Δ : PropContext (iplAlphabet A)}
    (h₁ : ∃ Γ₁', IsCommaContext Γ₁' ∧ IPLContextEquiv Γ₁ Γ₁') (h : LJProves Γ₂ Δ) :
    LJProves (iplComma Γ₁ Γ₂) Δ := by
  rcases h₁ with ⟨Γ₁', hc₁, he₁⟩
  exact .exch h.isLJSuccedent (.comma_congr he₁ (.refl _)) (.refl _) (h.weaken_left hc₁)

end Papers.arxiv_2301_02125
